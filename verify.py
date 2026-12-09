#!/usr/bin/env python3
"""Independent check: no monochromatic 3-term AP in each certificate, and the periodic
constructions rebuild the same colourings. Standard library only.  usage: python3 verify.py"""
import json, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")

def check(c, r):
    n = len(c)
    assert all(0 <= k < r for k in c) and len(set(c)) == r
    for d in range(1, n // 2 + 1):
        for x in range(n - 2 * d):
            if c[x] == c[x + d] == c[x + 2 * d]:
                return f"monochromatic AP {x+1},{x+1+d},{x+1+2*d}"
    return None

for r, e in sorted(json.load(open(os.path.join(D, "certificates.json"))).items(), key=lambda t: int(t[0])):
    r = int(r); c = [ord(ch) - 97 for ch in e["coloring"]]
    assert len(c) == e["n"]
    err = check(c, r)
    print(f"W({r},3) > {e['n']}: {'FAIL ' + err if err else 'OK (no monochromatic 3-AP in 1..%d)' % e['n']}")
    f = os.path.join(D, f"W_{r}_3_{e['n']}_construction.json")
    if os.path.exists(f):
        k = json.load(open(f)); p, g, s, m = k["p"], k["primitive_root"], k["s"], k["m"]
        lg = {pow(g, i, p): i for i in range(p - 1)}
        chi = lambda y: 0 if y == 0 else 1 + lg[y] % s
        rebuilt = [k["table"][x % m][chi(x % p)] for x in range(1, e["n"] + 1)]
        print(f"   construction table {m}x{s+1} rebuilds it: {rebuilt == c}")
