# New lower bounds for van der Waerden numbers W(r,3)

Explicit colourings proving

| r | previous best | new bound | certificate |
|---|---|---|---|
| 13 | W(13,3) > 2389 | **W(13,3) > 2396** | `certificates/W_13_3_2396.txt` |
| 14 | W(14,3) > 2461 | **W(14,3) > 2716** | `certificates/W_14_3_2716.txt` |
| 15 | W(15,3) > 2776 | **W(15,3) > 2910** | `certificates/W_15_3_2910.txt` |

Previous bounds: Roldán-Pensado, Raggi and Garibay, *Bounds for Sidon–Ramsey and van der Waerden numbers*, arXiv:2611.41715 (2026).

W(r,3) is the least N such that every r-colouring of {1,…,N} has a monochromatic 3-term arithmetic progression.
A certificate for W(r,3) > N is an r-colouring of {1,…,N} with none.

## The construction (r = 14, 15)

With p = 97, primitive root g = 5 and s dividing 96, let χ(0) = 0 and χ(y) = 1 + (log_g y mod s).
For a table π with m rows and s + 1 columns, colour

    c(x) = π[x mod m][χ(x mod 97)],   x = 1 … 2·97·m.

The tables satisfy π[a + t][j] = σ(π[a][j]) for a colour permutation σ made of disjoint cycles,
which is what makes the SAT search tractable. Parameters and full tables are in
`certificates/W_*_construction.json`; the write-up is `note/note.pdf`.

- r = 14: m = 14, s = 8, t = 2, σ = two 7-cycles (period 1358, so N = 2716)
- r = 15: m = 15, s = 6, t = 3, σ = three 5-cycles (period 1455, so N = 2910)

The r = 13 colouring is not periodic; it comes from a 12-colour colouring of the same type extended by local search.

## Verify

Plain Python (standard library, under a second):

    python3 verify.py

Lean 4 (v4.36.0, no Mathlib). `lean/Vdw/Basic.lean` defines `ValidColoring` and proves the checker sound;
each `Cert_*.lean` evaluates the checker in the kernel with `decide +kernel` (no `native_decide`):

    cd lean
    lake build
    lake env lean Vdw/Cert_r14_N2716.lean   # ~30-70 s, ~7 GB RAM

Each file ends with `#print axioms`, which reports only `propext`, `Classical.choice`, `Quot.sound`.

## Files

- `certificates/certificates.json`: colourings as letter strings (`a` = colour 0), same format as the arXiv:2611.41715 repository
- `certificates/W_r_3_N.txt`: the same colourings as space-separated integers
- `search/kimsym.py`, `search/kimsym_sweep.py`: the symmetric product SAT search (`python3 search/kimsym.py 14 14 97 12 8 2`); needs `python-sat`
- `search/kim.py`: the unrestricted product search; `search/tabuvdw.c`: interval extension by tabu search (used for r = 13)
- `search/emit_lean.py`: turns a certificate into a Lean file

## License

MIT
