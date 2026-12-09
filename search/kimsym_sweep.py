#!/usr/bin/env python3
"""Sweep the symmetric decomposed family (kimsym) for one r over a P window.
configs: P = m*p (p prime, gcd(m,p)=1), s | p-1 with s <= r-1 (chi = coset id, h = (p-1)/s),
t | m with o = m/gcd(m,t) dividing r and o >= 2.  Small P first.
sigma may have fixed colours (r mod o).
usage: kimsym_sweep.py r Pmin Pmax [mmax budget]"""
import sys, os, json, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kimsym import run

def isp(n): return n > 1 and all(n % q for q in range(2, int(n ** .5) + 1))
r, Pmin, Pmax = map(int, sys.argv[1:4])
mmax = int(sys.argv[4]) if len(sys.argv) > 4 else 30
budget = int(sys.argv[5]) if len(sys.argv) > 5 else 1000000
RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results")
cfgs = []
for m in range(2, mmax + 1):
    for p in range(5, Pmax // m + 1):
        P = m * p
        if not (Pmin <= P <= Pmax) or not isp(p) or m % p == 0: continue
        for s in range(3, r):
            if (p - 1) % s: continue
            ts = sorted(set(t for t in range(1, m) if m % t == 0 and m // gcd(m, t) >= 2 and m // gcd(m, t) <= r))
            for t in ts: cfgs.append((P, m, p, (p - 1) // s, s, t))
cfgs.sort()
print(f"{len(cfgs)} configs", flush=True)
for P, m, p, h, s, t in cfgs:
    t0 = time.time()
    try:
        st, line = run(r, m, p, h, s, t, budget, 1)
    except Exception as e:
        st, line = f"ERR {e}", None
    print(f"P={P} m={m} p={p} h={h} s={s} t={t}: {st} {time.time()-t0:.1f}s", flush=True)
    if line:
        fn = os.path.join(RES, f"cert_r{r}_N{2*P}_kimsym_m{m}_p{p}_s{s}_t{t}.json")
        json.dump({"r": r, "P": P, "m": m, "p": p, "h": h, "s": s, "t": t, "colouring_1_to_N": line}, open(fn, "w"))
        print(f"FOUND W({r},3) > {2*P} {fn}", flush=True)
