# New lower bounds for van der Waerden numbers W(r,3)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25031144.svg)](https://doi.org/10.5281/zenodo.25031144)

Cite as: A. Lodha, *New lower bounds for the van der Waerden numbers W(r,3), 13 ≤ r ≤ 17*, Zenodo (2026), doi:10.5281/zenodo.25031144.

**Paper:** [`paper/vdw_lower_bounds.pdf`](paper/vdw_lower_bounds.pdf) (full version, December 2026; LaTeX source alongside).
It also proves why symmetric searches of this kind cannot reach 17³ (Lemma 3) and lists, for r ≤ 24, which cases of
Heule's conjecture are now known (r ≤ 9 and r = 12, 13, 15, 16, 18, 19, 23) and which remain open.

Explicit colourings proving

| r | previous best | new bound | certificate |
|---|---|---|---|
| 13 | W(13,3) > 2389 | **W(13,3) > 2396** | `certificates/W_13_3_2396.txt` |
| 14 | W(14,3) > 2461 | **W(14,3) > 2716** | `certificates/W_14_3_2716.txt` |
| 15 | W(15,3) > 2776 | **W(15,3) > 4090** | `certificates/W_15_3_4090.txt` |
| 16 | W(16,3) > 3237 | **W(16,3) > 4137** | `certificates/W_16_3_4137.txt` |
| 17 | W(17,3) > 3620 | **W(17,3) > 4271** | `certificates/W_17_3_4271.txt` |

The r = 15 and r = 16 bounds exceed 15³ = 3375 and 16³ = 4096, so they confirm Heule's conjecture W(r,3) ≥ r³ for r = 15 and r = 16
(listed as open in arXiv:2611.41715, Open Problem 5).

Previous bounds: Roldán-Pensado, Raggi and Garibay, *Bounds for Sidon–Ramsey and van der Waerden numbers*, arXiv:2611.41715 (2026),
except W(17,3) > 3620, due to Y. Mouhib, *More lower bounds for Hales–Jewett and van der Waerden numbers*, arXiv:2611.22205 (2026).

W(r,3) is the least N such that every r-colouring of {1,…,N} has a monochromatic 3-term arithmetic progression.
A certificate for W(r,3) > N is an r-colouring of {1,…,N} with none.

## The construction (r = 14, 15)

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
