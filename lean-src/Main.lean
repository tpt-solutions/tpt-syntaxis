/-
  TPT Syntaxis — Lean Entry Point
  This file is the root of the Lean project, used for `lake env lean --run Main.lean`.
-/

import TPT.FFI
import TPT.Sandbox
import TPT.Resolved

def main : IO Unit := do
  IO.println "TPT Syntaxis Lean component loaded."
