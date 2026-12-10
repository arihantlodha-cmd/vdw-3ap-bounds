#!/usr/bin/env python3
"""Decomposed search with palette translation symmetry:
   pi[a + t][j] = sigma(pi[a][j])  (indices mod m),  sigma = (r / o) disjoint o-cycles on colours,
   o = m / gcd(m, t) (order of translation by t). Free rows: a in 0..g-1, g = gcd(m,t).
usage: kimsym.py r m p h s t [budget] [n_chi]"""
import sys, os, json, time
from math import gcd
from pysat.solvers import Cadical153
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kim import chi_solutions, patterns
from drive import valid

def run(r, m, p, h, s, t, budget, nchi, cyc=None):
    g = gcd(m, t); o = m // g
    # sigma: disjoint cycles of the given lengths (each dividing o), rest fixed.
    # default: floor(r/o) o-cycles + (r mod o) fixed colours
    if cyc is None: cyc = [o] * (r // o)
    assert all(o % L == 0 for L in cyc) and sum(cyc) <= r, (cyc, o, r)
    sig = list(range(r)); base = 0
    for L in cyc:
        for i in range(L): sig[base + i] = base + (i + 1) % L
        base += L
    def sigpow(c, e):
        for _ in range(e % o): c = sig[c]
        return c
    J = s + 1
    # cell (a, j) colour = sigma^e(free cell (a0, j)), a = a0 + e*t mod m  (a0 < g)
    rep = {}
    for a0 in range(g):
        a = a0
        for e in range(o):
            rep[(a % m)] = (a0, e); a += t
    v = lambda a0, j, k: (a0 * J + j) * r + k + 1
    coset, chis = chi_solutions(p, h, s, nchi)
    for ci, chi in enumerate(chis):
        T, cj = patterns(p, coset, chi, s)
        S = Cadical153()
        for a0 in range(g):
            for j in range(J):
                S.add_clause([v(a0, j, k) for k in range(r)])
                for k in range(r):
                    for k2 in range(k + 1, r): S.add_clause([-v(a0, j, k), -v(a0, j, k2)])
        # cell (a,j) has colour k  <=>  free cell (a0,j) has colour sigma^{-e}(k)
        def lit(a, j, k):
            a0, e = rep[a % m]
            return v(a0, j, sigpow(k, -e % o))
        cons = set()
        for (j1, j2, j3) in T:
            for a in range(m):
                for d1 in range(m):
                    cons.add(frozenset(((a, j1), ((a + d1) % m, j2), ((a + 2 * d1) % m, j3))))
        for j in range(J):
            for a in range(m):
                for d1 in range(1, m):
                    cons.add(frozenset(((a, j), ((a + d1) % m, j), ((a + 2 * d1) % m, j))))
        clauses = set()
        for c in cons:
            if len(c) == 1: return "TRIVIAL_UNSAT", None
            for k in range(r):
                clauses.add(tuple(sorted(set(-lit(a, j, k) for (a, j) in c))))
        for cl in clauses: S.add_clause(list(cl))
        S.add_clause([v(0, 0, 0)])
        S.conf_budget(budget)
        t0 = time.time(); res = S.solve_limited()
        print(f"  chi#{ci} |T|={len(T)} clauses={len(clauses)} {res} {time.time()-t0:.1f}s", flush=True)
        if res is True:
            M = set(l for l in S.get_model() if l > 0)
            free = {(a0, j): next(k for k in range(r) if v(a0, j, k) in M) for a0 in range(g) for j in range(J)}
            def colour(a, j):
                a0, e = rep[a % m]; return sigpow(free[(a0, j)], e)
            P = m * p
            z = [colour(x % m, cj[x % p]) for x in range(P)]
            line = [z[q % P] for q in range(1, 2 * P + 1)]
            assert valid(line)
            return "SAT", line
    return "NOSAT", None

if __name__ == "__main__":
    r, m, p, h, s, t = map(int, sys.argv[1:7])
    budget = int(sys.argv[7]) if len(sys.argv) > 7 else 2000000
    nchi = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    cyc = [int(v) for v in sys.argv[9].split(',')] if len(sys.argv) > 9 else None
    st, line = run(r, m, p, h, s, t, budget, nchi, cyc)
    print(f"r={r} m={m} p={p} h={h} s={s} t={t}: {st}", flush=True)
    if line:
        P = m * p
        fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", f"cert_r{r}_N{2*P}_kimsym_m{m}_p{p}_t{t}.json")
        json.dump({"r": r, "P": P, "m": m, "p": p, "h": h, "s": s, "t": t, "colouring_1_to_N": line}, open(fn, "w"))
        print(f"FOUND W({r},3) > {2*P} {fn}", flush=True)
