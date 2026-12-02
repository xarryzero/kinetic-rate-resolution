"""Audit every kernel theorem constant in the default project modules.

Use after 'lake build'. Run 'python verify_kernel.py' from this checkout
with the pinned Lake executable on PATH. Output is the complete inventory.
"""
from pathlib import Path
import os
import subprocess
import tempfile
from verify_lean import ROOT, SOURCES

AUDIT = """
import Lean.Util.CollectAxioms
open Lean Elab Command
private def auditedModules : Array Name := #[MODULE_NAMES]
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      if auditedModules.contains owner then
        match ci with
        | .axiomInfo a =>
          logInfo m!"KERNEL_AXIOM|{owner}|{name}|unsafe={a.isUnsafe}"
          unless a.isUnsafe do throwError m!"Project axiom {name}"
        | .thmInfo _ =>
          roots := roots.push name
          logInfo m!"ROOT|{owner}|{name}"
        | _ => pure ()
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let found := state.axioms.toList
  for ax in found do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"Unexpected transitive axiom {ax}"
  logInfo m!"COUNT|{roots.size}"
  logInfo m!"AXIOM_UNION|{found}"
"""

def main():
    names = [Path(s).stem for s in SOURCES]
    source = "".join(f"import {m}\n" for m in names)
    source += AUDIT.replace("MODULE_NAMES", ", ".join(chr(96) + m for m in names))
    with tempfile.TemporaryDirectory() as temporary:
        script = Path(temporary) / "AuditPaper1.lean"
        script.write_text(source, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(script)],
                                cwd=ROOT, env=os.environ, check=True, stdout=subprocess.PIPE)
        print(result.stdout.decode("utf-8"), end="")
if __name__ == "__main__":
    main()
