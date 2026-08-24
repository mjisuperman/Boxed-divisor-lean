# Boxed-divisor-lean

Lean 4 formalisation supporting the paper
*Boxed divisor correlations and band structure of ternary additive divisor sums*.

`Estermann.lean` contains the machine-verified combinatorial and algebraic
kernel of the paper:

* Section 3 — Theorem 1 (Disjointness) and the band-size bounds (11a), (11b);
* Section 8 / Appendix A — Lemma P in the disjointness regime (sub-Poisson)
  and the reduction (A.1);
* Section 11 — Theorems 9–11 (spectral second moment, locking criterion,
  disjoint-region scalar bound) and the extended trivial region (Theorem 11a);
* Appendix B — Lemmas F, F′ (bijective reindexing of F(q)), Theorem 12 (i)–(ii)
  (deep-window kernel) and the sign-necessary error bound (B.2)–(B.3).

Two statements are registered as named open problems (axioms, not sorries),
matching their "open" status in the paper: the deep-region estimate (28) and
the one-quarter law (B.4).

## Build

Requires Lean 4 (toolchain `v4.32.0`) and Mathlib (`v4.32.0`):

```sh
lake build          # or: lake env lean Estermann.lean
```
