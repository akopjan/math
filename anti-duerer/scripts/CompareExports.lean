module

public import Lake.CLI.Check

public section

/-!
# Data-only comparison of two existing NDJSON exports

Run with the installed trusted Lean and a trusted-only LEAN_PATH:
`lean --load-dynlib /TRUSTED_PREFIX/lib/lean/libLake_shared.so
  --run scripts/CompareExports.lean comparator.json challenge.ndjson solution.ndjson`.
This imports only installed Lake/Lean/LeanExport code. Project modules and
Lake configuration are never loaded. Exports and configuration are read as
data. Kernel replay and the sandboxed Comparator pipeline are separate checks.
Exit codes: 0 for comparison success, 1 for input/check failure, 2 for usage.
-/

namespace ExportComparison

open Lean Lake.Check

/-- Exact primitive list from the installed Lake/CLI/Check.lean (Lean 4.35.0-rc2). -/
def primitiveTargets : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
  ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
  ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
  ``optParam, ``autoParam, ``semiOutParam, ``outParam
]

def run (configPath challengePath solutionPath : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile configPath)
  let config ← IO.ofExcept (fromJson? json : Except String Lake.Check.Config)
  unless (config.definition_names.getD #[]).isEmpty do
    throw <| IO.userError "definition_names must be empty; this tool permits no definition holes"
  if config.theorem_names.isEmpty then
    throw <| IO.userError "theorem_names must be nonempty"
  let theoremNames := config.theorem_names.map String.toName
  let legalAxioms := config.permitted_axioms.map String.toName
  let standardAxioms := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in legalAxioms do
    unless standardAxioms.contains axiomName do
      throw <| IO.userError s!"Nonstandard permitted axiom: {axiomName}"
  IO.println "DATA-ONLY EXPORT COMPARISON: trusted Lake.Check APIs"
  IO.println s!"Parsing challenge export: {challengePath}"
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  IO.println s!"Parsing solution export: {solutionPath}"
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  let targets := theoremNames ++ legalAxioms
  IO.ofExcept <| Lake.Check.compareAt challenge solution targets #[] primitiveTargets
  IO.println "PASS: selected theorem and permitted-axiom types are identical."
  IO.println "PASS: fixed constants in the statement/primitive dependency closure are identical, including definition bodies."
  IO.ofExcept <| Lake.Check.checkAxioms solution theoremNames #[] legalAxioms
  IO.println s!"PASS: proof dependencies satisfy the axiom allowlist: {String.intercalate ", " (legalAxioms.toList.map Name.toString)}"
  for name in theoremNames do
    IO.println s!"Compared theorem: {name}"
  IO.println "PASS: export comparison phase only. Full Comparator and kernel replay are not certified by this tool."

end ExportComparison

def main (args : List String) : IO UInt32 := do
  match args with
  | [config, challenge, solution] =>
    try
      ExportComparison.run config challenge solution
      return 0
    catch error =>
      IO.eprintln s!"FAIL: {error}"
      return 1
  | _ =>
    IO.eprintln "Usage: lean --run CompareExports.lean CONFIG CHALLENGE.ndjson SOLUTION.ndjson"
    return 2
