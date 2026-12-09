#!/usr/bin/env python3
"""Emit a Lean certificate file from a colouring json {r, colouring_1_to_N}.
usage: emit_lean.py cert.json [name]"""
import sys, json, os
d = json.load(open(sys.argv[1]))
col = d["colouring_1_to_N"]; r = d["r"]; N = len(col)
name = sys.argv[2] if len(sys.argv) > 2 else f"r{r}_N{N}"
classes = [[t for t in range(1, N + 1) if col[t - 1] == k] for k in range(r)]
# independent re-check in python before emitting
for L in classes:
    S = set(L)
    for i, x in enumerate(L):
        for z in L[i + 1:]:
            assert not ((x + z) % 2 == 0 and (x + z) // 2 in S), (x, z)
assert sum(map(len, classes)) == N
body = ",\n  ".join(f"([{', '.join(map(str, L))}], {sum(1 << t for t in L)})" for L in classes)
out = f"""import Vdw.Basic
set_option maxRecDepth 100000
namespace Vdw

/-- {r} colour classes covering 1..{N}, each 3-AP-free (with bitmasks). -/
def cert_{name} : List (List Nat × Nat) := [
  {body}]

/-- W({r},3) > {N}: there is a {r}-colouring of {{1,…,{N}}} with no monochromatic 3-term AP.
Checked by kernel evaluation (`decide +kernel`), no `native_decide`. -/
theorem W_{r}_3_gt_{N} : WGt {r} {N} :=
  wgt_of_check {N} {r} cert_{name} (by decide +kernel)

end Vdw

#print axioms Vdw.W_{r}_3_gt_{N}
"""
fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Vdw", f"Cert_{name}.lean")
open(fn, "w").write(out)
print(fn)
