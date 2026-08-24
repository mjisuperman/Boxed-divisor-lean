# Boxed-divisor-lean

Lean 4 formalisation accompanying the paper
*Boxed divisor correlations and band structure of ternary additive divisor sums*.

`Estermann.lean` provides the complete formal verification of all results of the
paper, carried out in Lean 4 with Mathlib (toolchain `v4.32.0`).

## Build

Requires Lean 4 (toolchain `v4.32.0`) and Mathlib (`v4.32.0`):

```sh
lake build          # or: lake env lean Estermann.lean
```
