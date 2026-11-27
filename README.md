# Exact nullity of the coprime graph via the Mertens function — Lean 4 formalization

A complete, machine-checked Lean 4 / Mathlib formalization of the exact kernel
dimension of the loopless coprime graph adjacency matrix `A_n` and its looped
counterpart `B_n` on `{1, ..., n}`. This settles and disproves Michael Lugo's
conjecture on [MathOverflow 511676](https://mathoverflow.net/questions/511676)
(May 2026).

The formalization has **no `sorry`**, no custom `axiom`, and no `native_decide`.
All main theorems depend only on the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## Setup

Let `M(n) = ∑_{d=1}^n μ(d)` be the Mertens function, and let

```text
nsf(n) = #{1 ≤ d ≤ n : μ(d) = 0}
```

be the number of nonsquarefree integers up to `n`. Let `A_n` be the `n × n`
matrix with `(A_n)_{i,j} = 1` iff `i ≠ j` and `gcd(i+1, j+1) = 1`, and let
`B_n` be its looped version (the diagonal is also `1`).

## Main results

```lean
lemma loopedCoprimeMatrix_eq (n : ℕ) :
    loopedCoprimeMatrix n = (divMatrix n)ᵀ * Matrix.diagonal (muVec n) * divMatrix n

lemma coprimeMatrix_eq_core (n : ℕ) :
    coprimeMatrix n = (divMatrix n)ᵀ * coreMatrix n * divMatrix n

theorem loopedCoprimeMatrix_finrank_ker (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (loopedCoprimeMatrix n))) =
      nonsquarefreeCount n

theorem coprimeMatrix_finrank_ker (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix n))) =
      if mertens n = 1 then nonsquarefreeCount n + 1 else nonsquarefreeCount n
```

Consequences:

```lean
theorem coprimeMatrix_ne_nonsquarefreeCount_of_mertens_eq_one
    (n : ℕ) (hM : mertens n = 1) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix n))) ≠
      nonsquarefreeCount n

theorem coprimeMatrix_counterexample_one :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix 1))) =
      nonsquarefreeCount 1 + 1
```

Thus the nullity of the loopless coprime graph is `nsf(n)`, except when
`M(n) = 1`, where it is `nsf(n) + 1`. The first counterexample is `n = 1`
(`M(1) = 1`, `nsf(1) = 0`, nullity `1`); the smallest `n ≥ 2` with `M(n) = 1`
is `n = 94` (`M(94) = 1`, `nsf(94) = 35`, nullity `36`).

## Proof outline

1. **Möbius factorization** — `B_n = Z_nᵀ diag(μ) Z_n`, where `(Z_n)_{d,j} = [d ∣ j]`
   is unit upper-triangular, so `Z_n` is invertible over `ℚ`.
2. **Loopless core** — `A_n = Z_nᵀ (diag(μ) - μ μᵀ) Z_n`, using `Z_nᵀ μ = e_1`.
3. **Kernel dimension** — reduce both matrices by the invertible congruence `Z_n`;
   the kernel of `diag(μ)` has dimension `nsf(n)`, and the rank-one correction
   `μ μᵀ` contributes one extra dimension exactly when `M(n) = 1`.
4. **Counterexample** — instantiate at `n = 1`.

## Build

Requires Lean `v4.37.0-rc1`. Mathlib is pinned in `lake-manifest.json`.

```bash
lake exe cache get
lake build
```

Check the axioms:

```bash
lake env lean Axioms.lean
```

## Files

| File | Contents |
| --- | --- |
| `CoprimeGraph_MertensNullity.lean` | Full proof (namespace `CoprimeGraphMertens`) |
| `Axioms.lean` | `#print axioms` for the main theorems |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Reproducible build configuration |

## References

- Michael Lugo, *Nullity of the coprimality graph*, MathOverflow question 511676
  (May 2026).
- Möbius inversion and the Mertens function; the matrix factorization is
  self-contained in the file.
