#!/usr/bin/env python3
"""Targeted kimsym runs over sigma cycle types, for (r, m, p) whose period 2mp beats a target.
usage: kimsym_targets.py budget   (targets list below, most valuable first)"""
import sys, os, json, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kimsym import run

RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results")
budget = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
# (r, m, p): 2*m*p vs target
TARGETS = [
    (14, 15, 97),   # 2910 > 2744 (Heule conj r=14)
    (14, 14, 101),  # 2828 > 2744
    (14, 14, 103),  # 2884
    (16, 16, 103),  # 3296 > 3237 (record r=16)
    (16, 16, 109),  # 3488
    (16, 16, 113),  # 3616
    (16, 17, 97),   # 3298
    (17, 18, 101),  # 3636 > 3602 (record r=17)
    (17, 17, 109),  # 3706
    (17, 18, 103),  # 3708
]

def cycle_types(o, r):
    out = []
    for L in sorted((d for d in range(2, o + 1) if o % d == 0), reverse=True):
        kmax = r // L
        for k in (kmax, kmax - 1):
            if k >= 1 and [L] * k not in out: out.append([L] * k)
    return out

done = set()
log = os.path.join(RES, "kimsym_targets.done")
if os.path.exists(log): done = set(open(log).read().split("\n"))
for r, m, p in TARGETS:
    for s in range(3, r):
        if (p - 1) % s: continue
        for t in sorted(t for t in range(1, m) if m % t == 0):
            o = m // gcd(m, t)
            for cyc in cycle_types(o, r):
                key = f"{r} {m} {p} {s} {t} {','.join(map(str, cyc))}"
                if key in done: continue
                t0 = time.time()
                try: st, line = run(r, m, p, (p - 1) // s, s, t, budget, 1, cyc)
                except Exception as e: st, line = f"ERR {e}", None
                print(f"r={r} P={m*p} m={m} p={p} s={s} t={t} cyc={cyc}: {st} {time.time()-t0:.1f}s", flush=True)
                open(log, "a").write(key + "\n")
                if line:
                    fn = os.path.join(RES, f"cert_r{r}_N{2*m*p}_kimsym_m{m}_p{p}_s{s}_t{t}_c{'-'.join(map(str,cyc))}.json")
                    json.dump({"r": r, "P": m * p, "m": m, "p": p, "h": (p - 1) // s, "s": s, "t": t, "cyc": cyc,
                               "colouring_1_to_N": line}, open(fn, "w"))
                    print(f"FOUND W({r},3) > {2*m*p} {fn}", flush=True)
