#!/usr/bin/env python3
"""emit_lean_split.py cert.json NAME [r_override]: independent re-check, then Lean file using Vdw.Split
(one kernel decide per colour class + one for coverage)."""
import sys, json, os
d = json.load(open(sys.argv[1])); name = sys.argv[2]
c = d["colouring_1_to_N"]; N = len(c)
r = int(sys.argv[3]) if len(sys.argv) > 3 else d["r"]
assert sorted(set(c)) == list(range(r)), "colours must be exactly 0..r-1"
for dd in range(1, N // 2 + 1):
    for x in range(N - 2 * dd):
        assert not (c[x] == c[x + dd] == c[x + 2 * dd]), (x + 1, dd)
cls = [[t for t in range(1, N + 1) if c[t - 1] == k] for k in range(r)]
out = ["import Vdw.Split", "set_option maxRecDepth 100000", "namespace Vdw", ""]
for k, L in enumerate(cls):
    m = sum(1 << t for t in L)
    out.append(f"def {name}_c{k} : List Nat × Nat := ([{', '.join(map(str, L))}], {m})")
    out.append(f"theorem {name}_ok{k} : classOK {name}_c{k} = true := by decide +kernel")
lst = ", ".join(f"{name}_c{k}" for k in range(r))
out.append(f"def {name} : List (List Nat × Nat) := [{lst}]")
out.append(f"theorem {name}_cov : covers {N} ({name}.map Prod.snd) = true := by decide +kernel")
oks = ", ".join(f"{name}_ok{k}" for k in range(r))
out.append(f"theorem W_{r}_3_gt_{N} : WGt {r} {N} := wgt_of_check {N} {r} {name}\n"
           f"  (check_of_parts {N} {r} {name} rfl\n"
           f"    (by simp only [{name}, List.forall_mem_cons]; exact ⟨{oks}, by simp⟩) {name}_cov)")
out += ["end Vdw", "", f"#print axioms Vdw.W_{r}_3_gt_{N}"]
fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Vdw", f"Cert_{name}.lean")
open(fn, "w").write("\n".join(out) + "\n"); print(fn)
