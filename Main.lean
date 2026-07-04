/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
import Lean
import Comparator
import Lean4Checker.Replay
import Export.Parse

namespace Comparator

structure Context where
  projectDir : System.FilePath
  challengeModule : Lean.Name
  solutionModule : Lean.Name
  theoremNames : Array Lean.Name
  definitionNames : Array Lean.Name
  valuePinnedNames : Array Lean.Name
  legalAxioms : Array Lean.Name
  leanPrefix : System.FilePath
  gitLocation : System.FilePath
  enableNanoda : Bool
  whichLandrun : String
  whichLean4Export : String
  whichNanoda : String

abbrev M := ReaderT Context IO

structure LandrunArgs where
  cmd : String
  args : Array String
  envPass : Array String
  envOverride : Array (String × Option String) := #[]
  readablePaths : Array System.FilePath
  writablePaths : Array System.FilePath
  executablePaths : Array System.FilePath

@[inline]
def getTheoremNames : M (Array Lean.Name) := do return (← read).theoremNames

@[inline]
def getDefinitionNames : M (Array Lean.Name) := do return (← read).definitionNames

@[inline]
def getValuePinnedNames : M (Array Lean.Name) := do return (← read).valuePinnedNames

@[inline]
def getProjectDir : M System.FilePath := do return (← read).projectDir

@[inline]
def getChallengeModule : M Lean.Name := do return (← read).challengeModule

@[inline]
def getSolutionModule : M Lean.Name := do return (← read).solutionModule

@[inline]
def getLegalAxioms : M (Array Lean.Name) := do return (← read).legalAxioms

@[inline]
def getLeanPrefix : M System.FilePath := do return (← read).leanPrefix

@[inline]
def getGitLocation : M System.FilePath := do return (← read).gitLocation

@[inline]
def getNanodaEnabled : M Bool := do return (← read).enableNanoda

def queryGitLocation : IO System.FilePath := do
  let out ← IO.Process.run {
    cmd := "which",
    args := #["git"],
    stdout := .piped,
  }
  return out.trimAscii.toString

def queryLeanPrefix (projectDir : System.FilePath) : IO System.FilePath := do
  let out ← IO.Process.run {
    cmd := "lean",
    args := #["--print-prefix"],
    stdout := .piped,
    cwd := projectDir
  }
  return out.trimAscii.toString

def buildLandrunArgs (spawnArgs : LandrunArgs) : Array String :=
  let args := #["--best-effort", "--ro", "/", "--rw", "/dev", "-ldd", "-add-exec"]
  let args := spawnArgs.envPass.foldl (init := args) (fun acc env => acc ++ #["--env", env])
  let args := spawnArgs.readablePaths.foldl (init := args) (fun acc path => acc ++ #["--ro", path.toString])
  let args := spawnArgs.writablePaths.foldl (init := args) (fun acc path => acc ++ #["--rwx", path.toString])
  let args := spawnArgs.executablePaths.foldl (init := args) (fun acc path => acc ++ #["--rox", path.toString])
  args ++ #[spawnArgs.cmd] ++ spawnArgs.args

def runSandBoxedWithStdout (spawnArgs : LandrunArgs) : M String := do
  let args := buildLandrunArgs spawnArgs
  let { stdout, stderr, exitCode } ← IO.Process.output {
    cmd := (← read).whichLandrun,
    args,
    env := spawnArgs.envOverride
    cwd := (← getProjectDir)
  }
  IO.eprint stderr
  if exitCode != 0 then
    throw <| .userError s!"Child exited with {exitCode}"
  return stdout


def runSandBoxed (spawnArgs : LandrunArgs) : M Unit := do
  let args := buildLandrunArgs spawnArgs
  let proc ← IO.Process.spawn {
    cmd := (← read).whichLandrun,
    args,
    env := spawnArgs.envOverride
    cwd := (← getProjectDir)
  }
  let ret ← proc.wait
  if ret != 0 then
    throw <| .userError s!"Child exited with {ret}"

def safeLakeBuild (target : Lean.Name) : M Unit := do
  IO.println s!"Building {target}"
  let leanPrefix ← getLeanPrefix
  let projectDir ← getProjectDir
  let dotLakeDir := projectDir / ".lake"
  let gitLocation ← getGitLocation

  if !(← System.FilePath.pathExists dotLakeDir) then
    IO.FS.createDir dotLakeDir

  runSandBoxed {
    cmd := "lake",
    args := #["build", target.toString],
    envPass := #["PATH", "HOME", "LEAN_ABORT_ON_PANIC"]
    envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
    readablePaths := #[projectDir]
    writablePaths := #[dotLakeDir]
    executablePaths := #[leanPrefix, gitLocation]
  }

def safeExport (module : Lean.Name) (decls : Array Lean.Name) : M String := do
  IO.println s!"Exporting {decls} from {module}"
  let baseArgs := #[module.toString, "--"]
  let args := decls.foldl (·.push <| ·.toString) baseArgs

  let leanPrefix ← getLeanPrefix
  let projectDir ← getProjectDir
  let dotLakeDir := projectDir / ".lake"
  runSandBoxedWithStdout {
    cmd := (← read).whichLean4Export
    args := args,
    envPass := #["PATH", "HOME", "LEAN_PATH", "LEAN_ABORT_ON_PANIC"]
    envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
    readablePaths := #[projectDir, dotLakeDir]
    writablePaths := #[]
    executablePaths := #[leanPrefix]
  }

def runNanoda (solutionExport : String) : M Unit := do
  IO.println "Running nanoda kernel on solution"
  IO.FS.withTempFile fun config configPath => do
    let legalAxioms ← getLegalAxioms
    config.putStr <| Lean.Json.compress <| Lean.Json.mkObj [
      ("use_stdin", true),
      ("permitted_axioms", .arr <| legalAxioms.map (.str ∘ Lean.Name.toString)),
      ("unpermitted_axiom_hard_error", true),
      ("nat_extension", true),
      ("string_extension", true),
    ]
    config.flush

    let spawnArgs := {
      cmd := (← read).whichNanoda
      args := #[configPath.toString],
      envPass := #[]
      readablePaths := #[configPath.toString]
      writablePaths := #[]
      executablePaths := #[]
    }

    let args := buildLandrunArgs spawnArgs
    let proc ← IO.Process.spawn {
      cmd := (← read).whichLandrun,
      args,
      stdin := .piped
      env := spawnArgs.envOverride
      cwd := (← getProjectDir)
    }

    let (nanodaStdin, proc) ← proc.takeStdin
    nanodaStdin.putStr solutionExport
    nanodaStdin.flush
    let ret ← proc.wait
    if ret != 0 then
      throw <| .userError s!"Child exited with {ret}"

    IO.println "Nanoda kernel accepts the solution"

def runKernel (solution : Export.ExportedEnv) : M Unit := do
  IO.println "Running Lean default kernel on solution."
  let mut env ← Lean.mkEmptyEnvironment
  let mut constMap := solution.constMap
  -- Lean's kernel interprets just the addition of `Quot as adding all of these so adding them
  -- multiple times leads to errors.
  constMap := constMap.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  discard <| env.replay' constMap
  IO.println "Lean default kernel accepts the solution"

/-- The constants (from both type and value) that a declaration refers to. -/
private def declUsedConsts (info : Lean.ConstantInfo) : Array Lean.Name :=
  info.type.getUsedConstants
    ++ (((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])

/-- Value-pinning: for each value-pinned definition hole, require the solution's
value to be *definitionally equal* to the challenge's value.

The kernel's definitional equality builds in proof irrelevance, so this freezes
the **data** written in the challenge (it must match up to defeq) while leaving
the inner **proof** obligations free (a `sorryAx` proof-position in the challenge
is defeq to any real proof of the same proposition in the solution).

This is stronger than a plain definition hole (which pins only the *type*): it
prevents an agent from swapping the intended object for a degenerate one of the
same type, while still letting it fill the proof holes.

We use the kernel's own `isDefEq` rather than `MetaM.isDefEq`: the reconstructed
export environment is a bare *kernel* environment, so the kernel resolves
built-in constants (`Nat`, kernel-generated constructors/recursors, ...) natively,
which the elaborator's constant lookup would not find. -/
def checkValuePinned (challenge solution : Export.ExportedEnv)
    (names holeNames : Array Lean.Name) : M Unit := do
  if names.isEmpty then return
  IO.println "Checking value-pinned definitions (data frozen up to defeq; inner proofs free)."
  -- SOUNDNESS PREPASS. The defeq check below resolves *both* the challenge and the
  -- solution value in a single, solution-provided environment. That is only sound
  -- if every data-carrying constant a pinned value depends on is identical between
  -- challenge and solution. `compareAt` does NOT guarantee this: it walks only a
  -- definition hole's *type*, never its value, so a helper referenced solely inside
  -- a pinned value (`def base := 4` used as `{ n := base, .. }`) is never inspected.
  -- Without this prepass an agent launders a data change through such a helper
  -- (`def base := 6`): both values resolve `base` to the solution's copy and the
  -- defeq trivially holds. So we pin the value's dependency closure: every non-hole
  -- constant reachable from the challenge value that also exists in the solution
  -- must match the challenge exactly. Hole constants (theorem/def/value-pinned) are
  -- intentionally free; challenge-only constants (`sorryAx` at a proof position) are
  -- proofs, left to proof irrelevance in the defeq check.
  let holeSet := Std.HashSet.ofArray holeNames
  for name in names do
    let some startInfo := challenge.constMap[name]?
      | throw <| .userError s!"Value-pinned '{name}' is not present in the challenge."
    let mut stack := declUsedConsts startInfo
    let mut visited : Std.HashSet Lean.Name := {}
    while stack.size > 0 do
      let c := stack.back!
      stack := stack.pop
      if !visited.contains c then
        visited := visited.insert c
        if !holeSet.contains c then
          match challenge.constMap[c]?, solution.constMap[c]? with
          | some cc, some sc =>
            unless cc == sc do
              throw <| .userError s!"Value-pinned '{name}' depends on constant '{c}' that the solution redefines; data may not be laundered through a redefined helper."
            stack := stack ++ declUsedConsts cc
          | _, _ => pure ()
  -- Reconstruct an environment: the solution's constants (already verified by
  -- `compareAt` to match the challenge on every non-hole declaration, and by the
  -- prepass above to match on every non-hole constant a pinned value depends on),
  -- plus any challenge-only constants the challenge values refer to (notably
  -- `sorryAx` at the proof positions).
  let mut constMap := solution.constMap
  for (n, c) in challenge.constMap do
    unless constMap.contains n do
      constMap := constMap.insert n c
  constMap := constMap.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  let env ← (← Lean.mkEmptyEnvironment).replay' constMap
  for name in names do
    let some (.defnInfo chal) := challenge.constMap[name]?
      | throw <| .userError s!"Value-pinned '{name}' is not a definition in the challenge."
    let some (.defnInfo sol) := solution.constMap[name]?
      | throw <| .userError s!"Value-pinned '{name}' is not a definition in the solution."
    unless Lean.Kernel.isDefEqGuarded env {} chal.value sol.value do
      throw <| .userError
        s!"Value-pinned definition does not match challenge up to defeq: '{name}'"
  IO.println "Value-pinned definitions accepted."

def primitiveTargets : M (Array Lean.Name) := do
  -- The challenge needs to have all the built-in constants of the kernel, as the
  -- kernel makes no guarantees when fed other definitions here.
  -- List from `git grep new_persistent_expr_const src/kernel/`
  return #[
    -- ``Nat.zero,
    -- ``Nat.succ,
    ``Nat.add,
    ``Nat.sub,
    ``Nat.mul,
    ``Nat.pow,
    ``Nat.gcd,
    ``Nat.div,
    ``Nat.mod,
    ``Nat.beq,
    ``Nat.ble,
    ``Nat.land,
    ``Nat.lor,
    ``Nat.xor,
    ``Nat.shiftLeft,
    ``Nat.shiftRight,
    ``String.ofList,
  ]

def builtinTargets : M (Array Lean.Name) := do
  if ← getNanodaEnabled then
    -- TODO: fix when nanoda fixes its string handling
    let mut additional := #[``Nat, ``String, ``String.mk, ``Char, ``Char.ofNat, ``List]
    if (← getLegalAxioms).contains ``Quot.sound then
      additional := additional ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    return additional
  else
    return #[]

def stringStream (s : String) : BaseIO IO.FS.Stream := do
  let ref ← IO.mkRef {
    data := s.toByteArray
  }
  return IO.FS.Stream.ofBuffer ref

def verifyMatch (challengeExport : String) (solutionExport : String) :
    M Unit := do
  let challenge ← Export.parseStream (← stringStream challengeExport)
  let solution ← Export.parseStream (← stringStream solutionExport)
  let theoremNames ← getTheoremNames
  let definitionNames ← getDefinitionNames
  let valuePinned ← getValuePinnedNames
  -- Value-pinned holes are graded as definition holes (type pinned, axiom-checked)
  -- *and* additionally get a defeq value check below.
  let allDefHoles := definitionNames ++ valuePinned
  let targets := (← getTheoremNames) ++ (← getLegalAxioms)
  IO.ofExcept <| Comparator.compareAt challenge solution targets allDefHoles (← primitiveTargets)
  checkValuePinned challenge solution valuePinned (theoremNames ++ definitionNames ++ valuePinned)
  IO.ofExcept <| Comparator.checkAxioms solution theoremNames allDefHoles (← getLegalAxioms)
  if ← getNanodaEnabled then
    runNanoda solutionExport
  runKernel solution

def compareIt : M Unit := do
  let exportTargets := (← builtinTargets) ++ (← getTheoremNames) ++ (← getLegalAxioms)
    ++ (← primitiveTargets) ++ (← getDefinitionNames) ++ (← getValuePinnedNames)

  let challengeModule ← getChallengeModule
  safeLakeBuild challengeModule
  let challengeExport ← safeExport challengeModule exportTargets

  let solutionModule ← getSolutionModule
  safeLakeBuild solutionModule
  let solutionExport ← safeExport solutionModule exportTargets

  verifyMatch challengeExport solutionExport

  IO.println "Your solution is okay!"

structure Config where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  definition_names : Option (Array String) := none
  value_pinned_definitions : Option (Array String) := none
  permitted_axioms : Array String
  enable_nanoda : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr

def M.run (x : M α) (cfg : Config) : IO α := do
  let cwd ← IO.Process.getCurrentDir
  let leanPrefix ← queryLeanPrefix cwd
  let gitLocation ← queryGitLocation
  let whichLean4Export := (← IO.getEnv "COMPARATOR_LEAN4EXPORT").getD "lean4export"
  let whichLandrun := (← IO.getEnv "COMPARATOR_LANDRUN").getD "landrun"
  let whichNanoda := (← IO.getEnv "COMPARATOR_NANODA").getD "nanoda_bin"
  ReaderT.run x {
    projectDir := cwd
    challengeModule := cfg.challenge_module.toName,
    solutionModule := cfg.solution_module.toName,
    theoremNames := cfg.theorem_names.map String.toName,
    definitionNames := cfg.definition_names.getD #[] |>.map String.toName,
    valuePinnedNames := cfg.value_pinned_definitions.getD #[] |>.map String.toName,
    legalAxioms := cfg.permitted_axioms.map String.toName,
    leanPrefix := leanPrefix,
    gitLocation := gitLocation,
    enableNanoda := cfg.enable_nanoda,
    whichLean4Export,
    whichLandrun,
    whichNanoda
  }

end Comparator

def main (args : List String) : IO Unit := do
  let some (configPath : String) := args[0]?
    | throw <| .userError "Expected config file path as first argument."
  let content ← IO.FS.readFile configPath
  let config ← IO.ofExcept <| Lean.FromJson.fromJson? <| ← IO.ofExcept <| Lean.Json.parse content
  Comparator.M.run Comparator.compareIt config
