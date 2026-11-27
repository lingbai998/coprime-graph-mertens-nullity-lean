import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Exact Nullity of the Coprime Graph via the Mertens Function

This file formalizes the exact kernel dimension (multiplicity of the eigenvalue `0`)
of both the loopless coprime graph adjacency matrix `A_n` and its looped counterpart `B_n`
on `{1, ..., n}`, settling and disproving Michael Lugo's conjecture on MathOverflow 511676
(May 2026).

## Main Results

Let `M(n) = ∑_{d=1}^n μ(d)` be the Mertens function, and let
`nsf(n) = #{1 ≤ d ≤ n : μ(d) = 0}` be the number of nonsquarefree integers up to `n`.

1. `loopedCoprimeMatrix_eq`: `B_n = Z_nᵀ * diag(μ) * Z_n`, where `(Z_n)_{d,j} = [d ∣ j]`
   is unit upper-triangular (`det Z_n = 1`).
2. `coprimeMatrix_eq_core`: `A_n = Z_nᵀ * (diag(μ) - μ μᵀ) * Z_n`, using Möbius inversion
   `Z_nᵀ μ = e_1`.
3. `loopedCoprimeMatrix_finrank_ker`: For all `n`, `dim_ℚ ker(B_n) = nsf(n)`.
4. `coprimeMatrix_finrank_ker`: For all `n`,
   `dim_ℚ ker(A_n) = nsf(n) + 1` if `M(n) = 1`, and `nsf(n)` if `M(n) ≠ 1`.
5. `coprimeMatrix_counterexample_one`: Explicit failure of `dim ker(A_n) = nsf(n)` at `n = 1`
   (the smallest counterexample with `n ≥ 2` is `n = 94`, where `M(94) = 1`, `nsf(94) = 35`,
   and `dim ker(A_94) = 36`).
-/

set_option maxHeartbeats 400000

open scoped Matrix BigOperators
open Matrix Finset ArithmeticFunction

namespace CoprimeGraphMertens

/-- The adjacency matrix of the loopless coprime graph on `{1, ..., n}` over `ℚ`:
entry `(i, j)` is `1` iff `i ≠ j` and `gcd(i+1, j+1) = 1`. -/
def coprimeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i ≠ j ∧ Nat.Coprime (i.1 + 1) (j.1 + 1) then 1 else 0

/-- The looped coprime matrix on `{1, ..., n}` over `ℚ`:
entry `(i, j)` is `1` iff `gcd(i+1, j+1) = 1` (including `(0, 0)`). -/
def loopedCoprimeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if Nat.Coprime (i.1 + 1) (j.1 + 1) then 1 else 0

/-- The divisibility matrix `Z_n` on `{1, ..., n}`: entry `(d, j)` is `1` iff `(d+1) ∣ (j+1)`. -/
def divMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun d j => if (d.1 + 1) ∣ (j.1 + 1) then 1 else 0

/-- The Möbius vector `μ(1), ..., μ(n)` in `ℚ^n`. -/
def muVec (n : ℕ) : Fin n → ℚ :=
  fun d => (ArithmeticFunction.moebius (d.1 + 1) : ℚ)

/-- The Mertens function `M(n) = ∑_{k=1}^n μ(k)`. -/
def mertens (n : ℕ) : ℤ :=
  ∑ d : Fin n, ArithmeticFunction.moebius (d.1 + 1)

/-- The number of nonsquarefree integers in `{1, ..., n}` (OEIS A057627). -/
def nonsquarefreeCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun d : Fin n => ArithmeticFunction.moebius (d.1 + 1) = 0).card

/-- The core congruence matrix `M_n = diag(μ) - μ μᵀ`. -/
def coreMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal (muVec n) - Matrix.vecMulVec (muVec n) (muVec n)

/-! ### Step 1: Invertibility of the divisibility matrix `Z_n` -/

lemma divMatrix_blockTriangular (n : ℕ) : (divMatrix n).BlockTriangular id := by
  intro d j hjd
  simp only [divMatrix, Matrix.of_apply, ite_eq_right_iff]
  intro hdvd
  have hle : d.1 + 1 ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos j.1) hdvd
  exact absurd hle (not_le.mpr (Nat.add_lt_add_right hjd 1))

lemma det_divMatrix (n : ℕ) : (divMatrix n).det = 1 := by
  rw [Matrix.det_of_upperTriangular (divMatrix_blockTriangular n)]
  apply Finset.prod_eq_one
  intro d _
  simp [divMatrix]

lemma isUnit_divMatrix (n : ℕ) : IsUnit (divMatrix n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_divMatrix]
  exact isUnit_one

lemma isUnit_divMatrix_transpose (n : ℕ) : IsUnit (divMatrix n)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, det_divMatrix]
  exact isUnit_one

/-! ### Step 2: Möbius inversion and exact congruence factorizations -/

lemma sum_moebius_divisors_eq (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℚ)) = if m = 1 then 1 else 0 := by
  have hZ : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      apply Finset.sum_congr rfl
      intro d hd
      have hdiv_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
      simp [ArithmeticFunction.zeta_apply, Nat.ne_of_gt hdiv_pos]
    rw [← hsum, h]
  have hcast := congr_arg (Int.cast : ℤ → ℚ) hZ
  push_cast at hcast
  simpa using hcast

lemma sum_fin_dvd_moebius (n : ℕ) (m : ℕ) (hm0 : 0 < m) (hmn : m ≤ n) :
    (∑ d : Fin n, if (d.1 + 1) ∣ m then muVec n d else 0) = if m = 1 then 1 else 0 := by
  rw [← sum_moebius_divisors_eq m hm0]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (d : Fin n) _ => d.1 + 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact Nat.mem_divisors.mpr ⟨hd, Nat.ne_of_gt hm0⟩
  · intro d₁ _ d₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro b hb
    have hb_dvd : b ∣ m := Nat.dvd_of_mem_divisors hb
    have hb_pos : 0 < b := Nat.pos_of_mem_divisors hb
    have hb_le : b ≤ n := le_trans (Nat.le_of_dvd hm0 hb_dvd) hmn
    refine ⟨⟨b - 1, by omega⟩, ?_, Nat.sub_add_cancel hb_pos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Nat.sub_add_cancel hb_pos] using hb_dvd
  · intro d _
    rfl

lemma loopedCoprimeMatrix_eq (n : ℕ) :
    loopedCoprimeMatrix n = (divMatrix n)ᵀ * Matrix.diagonal (muVec n) * divMatrix n := by
  ext i j
  simp only [loopedCoprimeMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, divMatrix]
  have hrhs :
      ∑ k : Fin n, (∑ d : Fin n, (if d.1 + 1 ∣ i.1 + 1 then (1 : ℚ) else 0) *
        (if d = k then muVec n d else 0)) * (if k.1 + 1 ∣ j.1 + 1 then 1 else 0) =
      ∑ d : Fin n, if (d.1 + 1) ∣ Nat.gcd (i.1 + 1) (j.1 + 1) then muVec n d else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Nat.dvd_gcd_iff]
      by_cases hi : k.1 + 1 ∣ i.1 + 1 <;> by_cases hj : k.1 + 1 ∣ j.1 + 1 <;> simp [hi, hj]
    · intro d _ hdk
      simp [hdk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hrhs]
  have hg_pos : 0 < Nat.gcd (i.1 + 1) (j.1 + 1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos i.1)
  have hg_le : Nat.gcd (i.1 + 1) (j.1 + 1) ≤ n :=
    le_trans (Nat.gcd_le_left _ (Nat.succ_pos i.1)) i.2
  exact (sum_fin_dvd_moebius n _ hg_pos hg_le).symm

lemma divMatrix_transpose_mulVec_muVec (n : ℕ) (hn : 0 < n) :
    ((divMatrix n)ᵀ).mulVec (muVec n) = Pi.single (⟨0, hn⟩ : Fin n) (1 : ℚ) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, divMatrix, Matrix.of_apply]
  have hsum :
      (∑ d : Fin n, (if d.1 + 1 ∣ j.1 + 1 then (1 : ℚ) else 0) * muVec n d) =
      ∑ d : Fin n, if d.1 + 1 ∣ j.1 + 1 then muVec n d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> ring
  rw [hsum, sum_fin_dvd_moebius n (j.1 + 1) (Nat.succ_pos j.1) j.2]
  by_cases hj : j = ⟨0, hn⟩
  · subst hj; simp [Pi.single_eq_same]
  · have hj' : j.1 + 1 ≠ 1 := by
      intro h
      exact hj (Fin.ext (Nat.succ.inj h))
    simp [Pi.single_eq_of_ne hj, hj']
    intro h
    exact hj (Fin.ext (by simpa using h))

lemma mul_vecMulVec_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    A * Matrix.vecMulVec u u * Aᵀ = Matrix.vecMulVec (A.mulVec u) (A.mulVec u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  calc
    ∑ x : Fin n, (∑ y : Fin n, A i y * (u y * u x)) * A j x
        = ∑ x : Fin n, (∑ y : Fin n, A i y * u y) * (u x * A j x) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro y _
            ring
    _ = (∑ y : Fin n, A i y * u y) * (∑ x : Fin n, A j x * u x) := by
            rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            ring

lemma coprimeMatrix_eq_core (n : ℕ) :
    coprimeMatrix n = (divMatrix n)ᵀ * coreMatrix n * divMatrix n := by
  cases n with
  | zero =>
      ext i; exact Fin.elim0 i
  | succ m =>
      set hn : 0 < m + 1 := Nat.succ_pos m
      let e0 : Fin (m + 1) → ℚ := Pi.single (⟨0, hn⟩ : Fin (m + 1)) (1 : ℚ)
      have hdiff : coprimeMatrix (m + 1) =
          loopedCoprimeMatrix (m + 1) - Matrix.vecMulVec e0 e0 := by
        ext i j
        simp only [coprimeMatrix, loopedCoprimeMatrix, Matrix.sub_apply, Matrix.of_apply,
          Matrix.vecMulVec_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hi0 : i = ⟨0, hn⟩
          · subst hi0; simp [e0, Nat.coprime_one_left, Pi.single_eq_same]
          · have hnc : ¬ Nat.Coprime (i.1 + 1) (i.1 + 1) := by
              rw [Nat.coprime_self]
              intro h
              exact hi0 (Fin.ext (Nat.succ.inj h))
            simp [e0, Pi.single_eq_of_ne hi0, hnc]
            intro h
            exact hi0 (Fin.ext (by simpa using h))
        · have hprod : e0 i * e0 j = 0 := by
            by_cases hi0 : i = ⟨0, hn⟩
            · subst hi0
              have hj0 : j ≠ ⟨0, hn⟩ := Ne.symm hij
              simp [e0, Pi.single_eq_of_ne hj0]
              intro h
              exact hj0 (Fin.ext (by simpa using h))
            · simp [e0, Pi.single_eq_of_ne hi0]
              left
              intro h
              exact hi0 (Fin.ext (by simpa using h))
          simp [hij, hprod]
      rw [hdiff, loopedCoprimeMatrix_eq]
      dsimp only [e0]
      rw [← divMatrix_transpose_mulVec_muVec (m + 1) hn]
      have hvm := mul_vecMulVec_mul_transpose (divMatrix (m + 1))ᵀ (muVec (m + 1))
      rw [Matrix.transpose_transpose] at hvm
      rw [← hvm]
      simp only [coreMatrix, Matrix.mul_sub, Matrix.sub_mul]

/-! ### Step 3: Kernel dimension invariance under congruence `Zᵀ M Z` -/

lemma finrank_ker_congruence {n : ℕ} (Z M : Matrix (Fin n) (Fin n) ℚ) (hZ : IsUnit Z) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (Zᵀ * M * Z))) =
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M)) := by
  have hZt : IsUnit Zᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hZ
  obtain ⟨uZ, huZ⟩ := hZ
  obtain ⟨uZt, huZt⟩ := hZt
  let eZ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    { toLinearMap := Matrix.toLin' Z
      invFun := Matrix.toLin' (↑uZ⁻¹ : Matrix (Fin n) (Fin n) ℚ)
      left_inv := fun v => by
        change Matrix.toLin' (↑uZ⁻¹ : Matrix (Fin n) (Fin n) ℚ) (Matrix.toLin' Z v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← huZ, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]
      right_inv := fun v => by
        change Matrix.toLin' Z (Matrix.toLin' (↑uZ⁻¹ : Matrix (Fin n) (Fin n) ℚ) v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← huZ, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply] }
  have hZt_inj : Function.Injective (Matrix.toLin' Zᵀ) := by
    intro v w hvw
    have h1 := congr_arg (Matrix.toLin' (↑uZt⁻¹ : Matrix (Fin n) (Fin n) ℚ)) hvw
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← huZt,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one,
      LinearMap.id_apply, LinearMap.id_apply] at h1
    exact h1
  have hker_iff : ∀ v : Fin n → ℚ,
      v ∈ LinearMap.ker (Matrix.toLin' (Zᵀ * M * Z)) ↔ eZ v ∈ LinearMap.ker (Matrix.toLin' M) := by
    intro v
    change (Matrix.toLin' (Zᵀ * M * Z)) v = 0 ↔ (Matrix.toLin' M) (Matrix.toLin' Z v) = 0
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    constructor
    · intro h
      apply hZt_inj
      rw [h, LinearMap.map_zero]
    · intro h
      rw [h, LinearMap.map_zero]
  let eKer : LinearMap.ker (Matrix.toLin' (Zᵀ * M * Z)) ≃ₗ[ℚ] LinearMap.ker (Matrix.toLin' M) :=
    { toFun := fun v => ⟨eZ v.1, (hker_iff v.1).mp v.2⟩
      map_add' := fun v w => Subtype.ext (eZ.map_add v.1 w.1)
      map_smul' := fun r v => Subtype.ext (eZ.map_smul r v.1)
      invFun := fun w => ⟨eZ.symm w.1, (hker_iff (eZ.symm w.1)).mpr (by rw [eZ.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v => Subtype.ext (eZ.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (eZ.apply_symm_apply w.1) }
  exact LinearEquiv.finrank_eq eKer

/-! ### Step 4: Exact kernel dimension of `coreMatrix n` and `diagonal (muVec n)` -/

lemma sum_muVec_eq_mertens (n : ℕ) : (∑ d : Fin n, muVec n d) = (mertens n : ℚ) := by
  simp [muVec, mertens]

lemma mem_ker_coreMatrix_iff (n : ℕ) (w : Fin n → ℚ) :
    w ∈ LinearMap.ker (Matrix.toLin' (coreMatrix n)) ↔
      ∀ d : Fin n, muVec n d ≠ 0 → w d = ∑ k : Fin n, muVec n k * w k := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hw d hd
    have h := congr_fun hw d
    simp only [Matrix.toLin'_apply, coreMatrix, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_ite_eq', sub_mul] at h
    have hfac : muVec n d * (w d - ∑ k : Fin n, muVec n k * w k) = 0 := by
      simpa [mul_sub, Finset.mul_sum, mul_assoc] using h
    rcases mul_eq_zero.mp hfac with h0 | hdiff
    · exact absurd h0 hd
    · exact sub_eq_zero.mp hdiff
  · intro hw
    ext d
    simp only [Matrix.toLin'_apply, coreMatrix, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.zero_apply]
    by_cases hd : muVec n d = 0
    · simp [hd, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    · have hwd := hw d hd
      simp [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, Pi.mul_apply, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_ite_eq', sub_mul, mul_assoc, ite_mul, zero_mul]
      rw [hwd]
      have : (∑ x : Fin n, muVec n d * muVec n x * w x) =
          muVec n d * ∑ x : Fin n, muVec n x * w x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      have hthis : (∑ x : Fin n, muVec n d * (muVec n x * w x)) =
          muVec n d * ∑ x : Fin n, muVec n x * w x := by
        simpa [mul_assoc] using this
      rw [hthis, sub_self]

/-- Helper subtype of nonsquarefree indices in `Fin n`. -/
abbrev NSF (n : ℕ) := { d : Fin n // ArithmeticFunction.moebius (d.1 + 1) = 0 }

lemma card_NSF (n : ℕ) : Fintype.card (NSF n) = nonsquarefreeCount n := by
  rw [nonsquarefreeCount, Fintype.card_subtype]

lemma muVec_eq_zero_iff (n : ℕ) (d : Fin n) :
    muVec n d = 0 ↔ ArithmeticFunction.moebius (d.1 + 1) = 0 := by
  simp [muVec]

lemma finrank_ker_coreMatrix_of_mertens_ne_one (n : ℕ) (hM : mertens n ≠ 1) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coreMatrix n))) = nonsquarefreeCount n := by
  have hM_rat : (mertens n : ℚ) ≠ 1 := by exact_mod_cast hM
  have hchar : ∀ w : Fin n → ℚ,
      w ∈ LinearMap.ker (Matrix.toLin' (coreMatrix n)) ↔ ∀ d : Fin n, muVec n d ≠ 0 → w d = 0 := by
    intro w
    rw [mem_ker_coreMatrix_iff]
    constructor
    · intro hw
      set c : ℚ := ∑ k : Fin n, muVec n k * w k
      have hc : c = c * (mertens n : ℚ) := by
        calc
          c = ∑ k : Fin n, muVec n k * w k := rfl
          _ = ∑ k : Fin n, muVec n k * c := by
                apply Finset.sum_congr rfl
                intro k _
                by_cases hk : muVec n k = 0
                · simp [hk]
                · rw [hw k hk]
          _ = (∑ k : Fin n, muVec n k) * c := by rw [Finset.sum_mul]
          _ = c * (mertens n : ℚ) := by rw [sum_muVec_eq_mertens, mul_comm]
      have hc0 : c = 0 := by
        have h1 : c * (1 - (mertens n : ℚ)) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h0 | hne
        · exact h0
        · exact absurd (sub_eq_zero.mp hne).symm hM_rat
      intro d hd
      rw [hw d hd, hc0]
    · intro hw d hd
      have hsum : ∑ k : Fin n, muVec n k * w k = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : muVec n k = 0
        · simp [hk]
        · simp [hw k hk]
      rw [hw d hd, hsum]
  let e : LinearMap.ker (Matrix.toLin' (coreMatrix n)) ≃ₗ[ℚ] (NSF n → ℚ) :=
    { toFun := fun w d => w.1 d.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u =>
        ⟨fun d => if hd : ArithmeticFunction.moebius (d.1 + 1) = 0 then u ⟨d, hd⟩ else 0, by
          rw [hchar]
          intro d hd
          have hd' : ArithmeticFunction.moebius (d.1 + 1) ≠ 0 := by
            simpa [muVec_eq_zero_iff] using hd
          simp [hd']⟩
      left_inv := fun w => by
        ext d
        by_cases hd : ArithmeticFunction.moebius (d.1 + 1) = 0
        · simp [hd]
        · have hwd := (hchar w.1).mp w.2 d (by simpa [muVec_eq_zero_iff] using hd)
          simp [hd, hwd]
      right_inv := fun u => by
        ext d
        simp [d.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, card_NSF]

lemma finrank_ker_coreMatrix_of_mertens_eq_one (n : ℕ) (hM : mertens n = 1) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coreMatrix n))) = nonsquarefreeCount n + 1 := by
  have hM_rat : (mertens n : ℚ) = 1 := by exact_mod_cast hM
  let e : LinearMap.ker (Matrix.toLin' (coreMatrix n)) ≃ₗ[ℚ] ((NSF n → ℚ) × ℚ) :=
    { toFun := fun w => (fun d => w.1 d.1, ∑ k : Fin n, muVec n k * w.1 k)
      map_add' := fun w₁ w₂ => Prod.ext rfl (by simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun r w => Prod.ext rfl (by simp [Finset.mul_sum, mul_left_comm])
      invFun := fun p =>
        ⟨fun d => if hd : ArithmeticFunction.moebius (d.1 + 1) = 0 then p.1 ⟨d, hd⟩ else p.2, by
          rw [mem_ker_coreMatrix_iff]
          intro d hd
          have hd' : ArithmeticFunction.moebius (d.1 + 1) ≠ 0 := by
            simpa [muVec_eq_zero_iff] using hd
          have hsum : (∑ k : Fin n, muVec n k *
              (if hk : ArithmeticFunction.moebius (k.1 + 1) = 0 then p.1 ⟨k, hk⟩ else p.2)) =
              p.2 := by
            calc
              (∑ k : Fin n, muVec n k *
                  (if hk : ArithmeticFunction.moebius (k.1 + 1) = 0 then p.1 ⟨k, hk⟩ else p.2))
                  = ∑ k : Fin n, muVec n k * p.2 := by
                      apply Finset.sum_congr rfl
                      intro k _
                      by_cases hk : ArithmeticFunction.moebius (k.1 + 1) = 0
                      · simp [muVec, hk]
                      · simp [hk]
              _ = (∑ k : Fin n, muVec n k) * p.2 := by rw [Finset.sum_mul]
              _ = p.2 := by rw [sum_muVec_eq_mertens, hM_rat, one_mul]
          simp only [hd', if_false]
          conv_lhs => rw [← hsum]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : ArithmeticFunction.moebius (x.1 + 1) = 0 <;> simp [h]⟩
      left_inv := fun w => by
        ext d
        by_cases hd : ArithmeticFunction.moebius (d.1 + 1) = 0
        · simp [hd]
        · have hwd := (mem_ker_coreMatrix_iff n w.1).mp w.2 d
            (by simpa [muVec_eq_zero_iff] using hd)
          simp [hd, hwd]
      right_inv := fun p => Prod.ext (by ext d; simp [d.2]) (by
        calc
            (∑ k : Fin n, muVec n k *
                (if hk : ArithmeticFunction.moebius (k.1 + 1) = 0 then p.1 ⟨k, hk⟩ else p.2))
                = ∑ k : Fin n, muVec n k * p.2 := by
                    apply Finset.sum_congr rfl
                    intro k _
                    by_cases hk : ArithmeticFunction.moebius (k.1 + 1) = 0
                    · simp [muVec, hk]
                    · simp [hk]
            _ = (∑ k : Fin n, muVec n k) * p.2 := by rw [Finset.sum_mul]
            _ = p.2 := by rw [sum_muVec_eq_mertens, hM_rat, one_mul]) }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    card_NSF]

/-! ### Step 5: Main Theorems -/

/-- Exact nullity of the looped coprime matrix `B_n`: for every `n`,
`dim_ℚ ker(B_n)` equals the count of nonsquarefree integers in `{1, ..., n}`. -/
theorem loopedCoprimeMatrix_finrank_ker (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (loopedCoprimeMatrix n))) =
      nonsquarefreeCount n := by
  rw [loopedCoprimeMatrix_eq, finrank_ker_congruence (divMatrix n) _ (isUnit_divMatrix n)]
  have hchar : ∀ w : Fin n → ℚ,
      w ∈ LinearMap.ker (Matrix.toLin' (Matrix.diagonal (muVec n))) ↔
        ∀ d : Fin n, muVec n d ≠ 0 → w d = 0 := by
    intro w
    rw [LinearMap.mem_ker]
    constructor
    · intro hw d hd
      have h := congr_fun hw d
      simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.mul_apply, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hd
    · intro hw
      ext d
      simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.mul_apply, Pi.zero_apply]
      by_cases hd : muVec n d = 0
      · simp [hd]
      · simp [hw d hd]
  let e : LinearMap.ker (Matrix.toLin' (Matrix.diagonal (muVec n))) ≃ₗ[ℚ] (NSF n → ℚ) :=
    { toFun := fun w d => w.1 d.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u =>
        ⟨fun d => if hd : ArithmeticFunction.moebius (d.1 + 1) = 0 then u ⟨d, hd⟩ else 0, by
          rw [hchar]
          intro d hd
          have hd' : ArithmeticFunction.moebius (d.1 + 1) ≠ 0 := by
            simpa [muVec_eq_zero_iff] using hd
          simp [hd']⟩
      left_inv := fun w => by
        ext d
        by_cases hd : ArithmeticFunction.moebius (d.1 + 1) = 0
        · simp [hd]
        · have hwd := (hchar w.1).mp w.2 d (by simpa [muVec_eq_zero_iff] using hd)
          simp [hd, hwd]
      right_inv := fun u => by
        ext d
        simp [d.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, card_NSF]

/-- Exact Mertens-function nullity dichotomy for the loopless coprime graph `A_n`:
`dim_ℚ ker(A_n) = nsf(n) + 1` whenever `M(n) = 1`, and `nsf(n)` whenever `M(n) ≠ 1`. -/
theorem coprimeMatrix_finrank_ker (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix n))) =
      if mertens n = 1 then nonsquarefreeCount n + 1 else nonsquarefreeCount n := by
  rw [coprimeMatrix_eq_core, finrank_ker_congruence (divMatrix n) _ (isUnit_divMatrix n)]
  split_ifs with hM
  · exact finrank_ker_coreMatrix_of_mertens_eq_one n hM
  · exact finrank_ker_coreMatrix_of_mertens_ne_one n hM

/-- Whenever the Mertens function hits `M(n) = 1` (e.g., `n = 1, 94, 97, 98, 99, 100, ...`),
the nullity of the coprime graph strictly exceeds the nonsquarefree count by `1`,
disproving the conjecture on MathOverflow 511676. -/
theorem coprimeMatrix_ne_nonsquarefreeCount_of_mertens_eq_one (n : ℕ) (hM : mertens n = 1) :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix n))) ≠ nonsquarefreeCount n := by
  rw [coprimeMatrix_finrank_ker, if_pos hM]
  omega

/-- Explicit base counterexample at `n = 1` (`M(1) = 1`, `nsf(1) = 0`, `dim ker(A_1) = 1`). -/
theorem coprimeMatrix_counterexample_one :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (coprimeMatrix 1))) =
      nonsquarefreeCount 1 + 1 := by
  have hM : mertens 1 = 1 := by
    simp [mertens, ArithmeticFunction.moebius_apply_one]
  rw [coprimeMatrix_finrank_ker, if_pos hM]

end CoprimeGraphMertens
