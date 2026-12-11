# New lower bounds for van der Waerden numbers W(r,3) and Heule's conjecture for r = 15, 16

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25031144.svg)](https://doi.org/10.5281/zenodo.25031144)

Cite as: A. Lodha, *Heule's conjecture for 15 and 16 colours and new lower bounds for W(r,3)*, Zenodo (2026), doi:10.5281/zenodo.25031144.

**Paper:** [`paper/vdw_lower_bounds.pdf`](paper/vdw_lower_bounds.pdf) (full version, December 2026; LaTeX source alongside).
It also proves why symmetric searches of this kind cannot reach 17³ (Lemma 3) and lists, for r ≤ 24, which cases of
Heule's conjecture are now known (r ≤ 9 and r = 12, 13, 15, 16, 18, 19, 23) and which remain open.

> **Correction (11 December 2026).** W(14,3) > 2716 is *not* a new bound: S. Schubr had already shown W(14,3) > 2717
> (Zenodo, 3 December 2026, doi:10.5281/zenodo.24791336). Several other bounds posted in the two weeks before this
> work were also missed in the first version; the comparisons below and the paper have been corrected. The first
> note, `note/note.pdf`, predates this correction. Thanks to Miguel Raggi for pointing these out.

Explicit colourings proving

| r | previous best | new bound | certificate |
|---|---|---|---|
| 11 | W(11,3) > 1292 (IRSI, September 2026) | **W(11,3) > 1298** | `certificates/W_11_3_1298.txt` |
| 13 | W(13,3) > 2392 (Horton, doi:10.5281/zenodo.24853406) | **W(13,3) > 2396** | `certificates/W_13_3_2396.txt` |
| 15 | W(15,3) > 2911 (Schubr, doi:10.5281/zenodo.24791336) | **W(15,3) > 4090** | `certificates/W_15_3_4090.txt` |
| 16 | W(16,3) > 3250 (Schubr) | **W(16,3) > 4137** | `certificates/W_16_3_4137.txt` |
| 17 | W(17,3) > 3919 (Schubr) | **W(17,3) > 4271** | `certificates/W_17_3_4271.txt` |

The r = 15 and r = 16 bounds exceed 15³ = 3375 and 16³ = 4096, so they confirm Heule's conjecture W(r,3) ≥ r³ for r = 15 and r = 16
(listed as open in arXiv:2611.41715, Open Problem 5). Later on the same day, R. Ding independently posted W(15,3) > 4091,
W(16,3) > 4113 and W(17,3) > 4222 (doi:10.5281/zenodo.25033719).

The repository also contains a 14-colouring of {1,…,2716} (`certificates/W_14_3_2716.txt`), found by the same search;
it is one point short of Schubr's W(14,3) > 2717 and is kept for reference.

**Update (11 December 2026): W(11,3) > 1298.** The 11-colouring of {1,…,1298} improves the previous bound
W(11,3) > 1292 (IRSI, September 2026). It comes from a new partially symmetric construction: an 11-colouring of
Z_633 in which 3 colours are cycled by the translation x ↦ x + 211 on an invariant region and the other 8 colours are
free, all invariant under x ↦ 367x (order 10). It has no monochromatic 3-term AP mod 633, so its periodic extension
colours {1,…,1266}; tabu local search then extends it at both ends to 1298 points. The base colouring and its
parameters are in `certificates/W_11_3_1266_partial_base.json`, and `lean/Vdw/Cert_r11_N1298.lean` checks the
1298-colouring in Lean 4 by kernel evaluation (`decide +kernel`, axioms propext, Classical.choice, Quot.sound only).
Heule's conjecture for r = 11 (W(11,3) ≥ 1331) remains open.

W(r,3) is the least N such that every r-colouring of {1,…,N} has a monochromatic 3-term arithmetic progression.
A certificate for W(r,3) > N is an r-colouring of {1,…,N} with none.

## The construction (r = 15, and the 14-colouring of [2716])

The r = 15 colouring is a 5 × 13 table. With p = 409 and primitive root g = 21, let χ(0) = 0 and
χ(y) = 1 + (log_21 y mod 12) for y ≠ 0, and colour c(x) = π[x mod 5][χ(x mod 409)] for x = 1 … 4090, where

    π = [[14, 0, 5, 12, 2, 6, 10, 1, 8, 11, 4, 7, 13],
         [10, 1, 6, 13, 3, 7, 11, 2, 9, 12, 0, 8, 14],
         [11, 2, 7, 14, 4, 8, 12, 3, 5, 13, 1, 9, 10],
         [12, 3, 8, 10, 0, 9, 13, 4, 6, 14, 2, 5, 11],
         [13, 4, 9, 11, 1, 5, 14, 0, 7, 10, 3, 6, 12]]

Each row is the previous one with σ applied, σ = (0 1 2 3 4)(5 6 7 8 9)(10 11 12 13 14).

More generally, with p prime, a primitive root g and s dividing p − 1, let χ(0) = 0 and χ(y) = 1 + (log_g y mod s).
For a table π with m rows and s + 1 columns, colour

    c(x) = π[x mod m][χ(x mod p)],   x = 1 … 2·p·m.

The tables satisfy π[a + t][j] = σ(π[a][j]) for a colour permutation σ made of disjoint cycles,
which is what makes the SAT search tractable. Parameters and full tables are in
`certificates/W_*_construction.json`; the full paper is `paper/vdw_lower_bounds.pdf` (the shorter first note is `note/note.pdf`).

- r = 14: m = 14, p = 97, g = 5, s = 8, t = 2, σ = two 7-cycles (period 1358, so N = 2716)
- r = 15: m = 5, p = 409, s = 12, t = 1, σ = three 5-cycles (period 2045, so N = 4090)
- (earlier r = 15 certificate, superseded: m = 15, p = 97, s = 6, t = 3, N = 2910; files kept)

The r = 13, 16 and 17 colourings are not periodic. They come from a periodic colouring with fewer colours (12 colours for r = 13,
the 15-colour colouring of 1..4090 for r = 16, 17) plus one or two new colours, extended at both ends by tabu search
(`search/tabuvdw.c`).

## Verify

Plain Python (standard library, under a second):

    python3 verify.py

Lean 4 (v4.36.0, no Mathlib). `lean/Vdw/Basic.lean` defines `ValidColoring` and proves the checker sound;
each `Cert_*.lean` evaluates the checker in the kernel with `decide +kernel` (no `native_decide`):

    cd lean
    lake build
    lake env lean Vdw/Cert_r15_N4090.lean   # ~60 s, ~1.4 GB RAM (split checker, Vdw/Split.lean)
    lake env lean Vdw/Cert_r16_N4137.lean   # ~70 s, ~1.4 GB
    lake env lean Vdw/Cert_r17_N4271.lean   # ~65 s, ~1.4 GB
    lake env lean Vdw/Cert_r14_N2716.lean   # ~30-70 s, ~7 GB RAM (single decide)

Each file ends with `#print axioms`, which reports only `propext`, `Classical.choice`, `Quot.sound`.

## Files

- `certificates/certificates.json`: colourings as letter strings (`a` = colour 0), same format as the arXiv:2611.41715 repository
- `certificates/W_r_3_N.txt`: the same colourings as space-separated integers
- `search/kimsym.py`, `search/kimsym_sweep.py`: the symmetric product SAT search (`python3 search/kimsym.py 14 14 97 12 8 2`); needs `python-sat`
- `search/kim.py`: the unrestricted product search; `search/tabuvdw.c`: interval extension by tabu search (used for r = 13)
- `search/emit_lean.py`, `search/emit_lean_split.py`: turn a certificate into a Lean file (single / per-class checks)

## License

MIT
