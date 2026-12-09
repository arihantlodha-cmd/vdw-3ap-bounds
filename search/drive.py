#!/usr/bin/env python3
"""Drive sls over (P, cyclic subgroup <u>) for r colours. Saves certificates of W(r,3) > 2P.
usage: drive.py r Pmin Pmax hmin hmax secs [seeds] [Pstep]
"""
import sys, subprocess, json, os
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "..", "results")

def gens(P, hmin, hmax):
    seen = set(); out = []
    for u in range(2, P):
        if gcd(u, P) != 1: continue
        x, k = u, 1
        H = [1]
        while x != 1:
            H.append(x); x = x * u % P; k += 1
            if k > hmax: break
        if not (hmin <= k <= hmax) or x != 1: continue
        key = tuple(sorted(H))
        if key in seen: continue
        seen.add(key); out.append((k, u))
    out.sort()
    return out

def valid(line):
    cls = {}
    for t, k in enumerate(line, 1): cls.setdefault(k, []).append(t)
    for L in cls.values():
        S = set(L)
        for i, x in enumerate(L):
            for z in L[i + 1:]:
                if (x + z) % 2 == 0 and (x + z) // 2 in S: return False
    return True

if __name__ == "__main__":
    r = int(sys.argv[1])
    if ',' in sys.argv[2]:
        Plist = [int(x) for x in sys.argv[2].split(',')]; Pmin = Pmax = 0
    else:
        Plist = None; Pmin, Pmax = int(sys.argv[2]), int(sys.argv[3])
    hmin, hmax = int(sys.argv[4]), int(sys.argv[5]); secs = float(sys.argv[6])
    seeds = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    step = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    Ps = Plist if Plist else (range(Pmin, Pmax + 1, step) if step > 0 else range(Pmax, Pmin - 1, step))
    for P in Ps:
        for k, u in gens(P, hmin, hmax):
            for s in range(seeds):
                out = os.path.join(RES, f"tmp_{r}_{P}_{u}.txt")
                res = subprocess.run([os.path.join(HERE, "sls"), str(P), str(u), str(r), str(secs), str(s + 1), out],
                                     capture_output=True, text=True).stdout.strip()
                print(f"|H|={k} {res}", flush=True)
                if res.startswith("ORBIT_HAS_AP"): break
                if res.startswith("SOLVED"):
                    z = [int(l) for l in open(out)]
                    os.remove(out)
                    line = [z[t % P] for t in range(1, 2 * P + 1)]
                    assert valid(line)
                    fn = os.path.join(RES, f"cert_r{r}_N{2*P}_P{P}_u{u}.json")
                    json.dump({"r": r, "P": P, "u": u, "colouring_1_to_N": line}, open(fn, "w"))
                    print(f"FOUND W({r},3) > {2*P} {fn}", flush=True)
                    break
