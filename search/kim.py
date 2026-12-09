#!/usr/bin/env python3
"""Decomposed exact search for 3-AP-free r-colourings of Z_P, P = m*p (gcd(m,p)=1, p prime):

    c(x) = pi[x mod m][ chi(x mod p) ],   chi : Z_p -> {0..s-1} u {Z},  chi(0) = Z,
    chi constant on cosets of H <= Z_p^*  (|H| = h).

Step 1 (SAT, tiny): chi on the (p-1)/h cosets with s classes, no 3-AP inside Z_p^* (nonzero terms)
        is mono  [needed because the same-residue APs (d1=0) see pi[a] applied to chi].
Step 2: T = set of chi-patterns (j1,j2,j3) over all APs b,b+d2,b+2d2 in Z_p with d2 != 0.
Step 3 (SAT, small): palettes pi[a][j] in {0..r-1}, a in Z_m, j in {0..s-1, Z}, such that
   for every (d1,d2) != (0,0) mod (m,p) and every (a,b): the three cells are not one colour.
   d2 != 0:  cells (a,j1),(a+d1,j2),(a+2d1,j3) for (j1,j2,j3) in T, all a, all d1 (incl. 0)
   d2 == 0:  cells (a,j),(a+d1,j),(a+2d1,j) for all j, d1 != 0 (if 2d1 = 0 mod m: pair rule)
A solution gives a colouring of Z_P with no 3-AP mod P => valid on [2P] => W(r,3) > 2P.

usage: kim.py r m p h s [n_chi] [conf_budget]
"""
import sys, os, json, time
from pysat.solvers import Cadical153
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from drive import valid

def prim_root(p):
    fs = [q for q in range(2, p) if (p - 1) % q == 0 and all(q % t for t in range(2, int(q**.5) + 1))]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))

def chi_solutions(p, h, s, limit, seed=0):
    g = prim_root(p); nc = (p - 1) // h
    coset = [None] * p; x = 1
    for e in range(p - 1):
        coset[x] = e % nc; x = x * g % p
    # APs with nonzero terms, up to scaling by H (scale d to coset reps)
    tri = set()
    for j in range(nc):
        d = pow(g, j, p)
        for b in range(1, p):
            if (b + d) % p and (b + 2 * d) % p:
                tri.add(frozenset((coset[b], coset[(b + d) % p], coset[(b + 2 * d) % p])))
    if any(len(t) == 1 for t in tri): return coset, []
    v = lambda i, k: i * s + k + 1
    S = Cadical153()
    for i in range(nc):
        S.add_clause([v(i, k) for k in range(s)])
        for k in range(s):
            for k2 in range(k + 1, s): S.add_clause([-v(i, k), -v(i, k2)])
    for t in tri:
        for k in range(s): S.add_clause([-v(i, k) for i in t])
    for i in range(min(nc, s)):  # colour-symmetry breaking (first-appearance order)
        for k in range(i + 1, s): S.add_clause([-v(i, k)])
    out = []
    while len(out) < limit and S.solve():
        M = set(l for l in S.get_model() if l > 0)
        chi = [next(k for k in range(s) if v(i, k) in M) for i in range(nc)]
        out.append(chi)
        S.add_clause([-v(i, chi[i]) for i in range(nc)])
    return coset, out

def patterns(p, coset, chi, s):
    Z = s
    cj = [Z] + [chi[coset[b]] for b in range(1, p)]
    T = set()
    for d in range(1, p):
        for b in range(p):
            T.add((cj[b], cj[(b + d) % p], cj[(b + 2 * d) % p]))
    return T, cj

def palette(r, m, s, T, budget):
    J = s + 1  # j in 0..s-1 and Z = s
    v = lambda a, j, k: (a * J + j) * r + k + 1
    S = Cadical153()
    for a in range(m):
        for j in range(J):
            S.add_clause([v(a, j, k) for k in range(r)])
            for k in range(r):
                for k2 in range(k + 1, r): S.add_clause([-v(a, j, k), -v(a, j, k2)])
    cons = set()
    for (j1, j2, j3) in T:
        for a in range(m):
            for d1 in range(m):
                cons.add(frozenset(((a, j1), ((a + d1) % m, j2), ((a + 2 * d1) % m, j3))))
    for j in range(J):
        for a in range(m):
            for d1 in range(1, m):
                cons.add(frozenset(((a, j), ((a + d1) % m, j), ((a + 2 * d1) % m, j))))
    for c in cons:
        if len(c) == 1: return "TRIVIAL_UNSAT", None
        for k in range(r): S.add_clause([-v(a, j, k) for (a, j) in c])
    # symmetry breaking: if constraints force pi[0] injective (all pairs of cells at a=0 appear
    # together in a 2-cell constraint), fix pi[0][j] = j; else just pi[0][0] = 0.
    pairs0 = set()
    for c in cons:
        if len(c) == 2 and all(a == 0 for (a, j) in c):
            pairs0.add(frozenset(j for (a, j) in c))
    if len(pairs0) == J * (J - 1) // 2 and J <= r:
        for j in range(J): S.add_clause([v(0, j, j)])
    else:
        S.add_clause([v(0, 0, 0)])
    S.conf_budget(budget)
    res = S.solve_limited()
    if res is True:
        M = set(l for l in S.get_model() if l > 0)
        pi = [[next(k for k in range(r) if v(a, j, k) in M) for j in range(J)] for a in range(m)]
        return "SAT", pi
    return ("UNSAT" if res is False else "UNKNOWN"), None

if __name__ == "__main__":
    r, m, p, h, s = map(int, sys.argv[1:6])
    nchi = int(sys.argv[6]) if len(sys.argv) > 6 else 20
    budget = int(sys.argv[7]) if len(sys.argv) > 7 else 300000
    P = m * p
    t0 = time.time()
    coset, chis = chi_solutions(p, h, s, nchi)
    print(f"r={r} P={P}={m}*{p} h={h} s={s}: {len(chis)} chi found ({time.time()-t0:.1f}s)", flush=True)
    for idx, chi in enumerate(chis):
        T, cj = patterns(p, coset, chi, s)
        t = time.time(); st, pi = palette(r, m, s, T, budget)
        print(f"  chi#{idx} |T|={len(T)} palette {st} {time.time()-t:.1f}s", flush=True)
        if pi:
            z = [pi[x % m][cj[x % p]] for x in range(P)]
            line = [z[t % P] for t in range(1, 2 * P + 1)]
            assert valid(line), "verification failed"
            fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results",
                              f"cert_r{r}_N{2*P}_kim_m{m}_p{p}_h{h}_s{s}.json")
            json.dump({"r": r, "P": P, "m": m, "p": p, "h": h, "s": s, "chi": chi, "pi": pi,
                       "colouring_1_to_N": line}, open(fn, "w"))
            print(f"FOUND W({r},3) > {2*P} {fn}", flush=True)
            break
