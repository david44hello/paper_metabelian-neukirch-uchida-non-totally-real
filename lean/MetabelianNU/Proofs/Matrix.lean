-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import MetabelianNU.Proofs.RankBound

/-! # From rational nondegeneracy of the matrix to the ranks of the row lattices -/

public section
namespace MetabelianNU

private theorem intCast_nonzero {n : ℕ} {d : Fin n → ℤ} (hd : d ≠ 0) :
    (fun i => (d i : ℚ)) ≠ 0 := by
  intro h
  apply hd
  funext i
  exact Int.cast_injective (α := ℚ) ((congrFun h i).trans Int.cast_zero.symm)

private theorem row_combination {F : Type*} [Field F] [CharZero F] {k m R : ℕ}
    (M : Matrix (Fin k) (Fin m) F)
    (A : Matrix (Fin k) (Fin R) F) (B : Matrix (Fin m) (Fin R) F)
    (a : F) (hfac : A * B.transpose = a • M) (d : Fin k → ℤ) (c : Fin m → ℤ) :
    (∑ i, d i • A.row i) ⬝ᵥ (∑ j, c j • B.row j) =
      a * ∑ i, ∑ j, ((d i : ℚ) : F) * ((c j : ℚ) : F) * M i j := by
  have pair (i : Fin k) (j : Fin m) : A.row i ⬝ᵥ B.row j = a * M i j := by
    change (A * B.transpose) i j = _
    rw [hfac, Matrix.smul_apply, smul_eq_mul]
  rw [sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_dotProduct, dotProduct_smul, pair, zsmul_eq_mul, zsmul_eq_mul,
    Rat.cast_intCast, Rat.cast_intCast]
  ac_rfl

/-- A scaled factorization accommodates the common scalar used to put the
entries inside the convergence domain of the exponential. -/
theorem lemma_4_1_matrix_proved {F : Type*} [Field F] [CharZero F] {k m R : ℕ}
    (hk : 0 < k) (hm : 0 < m) (M : Matrix (Fin k) (Fin m) F) (hr : M.rank = R)
    (A : Matrix (Fin k) (Fin R) F) (B : Matrix (Fin m) (Fin R) F)
    (a : F) (ha : a ≠ 0) (hfac : A * B.transpose = a • M)
    (hnd : ∀ d : Fin k → ℚ, ∀ c : Fin m → ℚ, d ≠ 0 → c ≠ 0 →
      (∑ i, ∑ j, (d i : F) * (c j : F) * M i j) ≠ 0)
    (hW : R * (k + m) < k * m → WaldschmidtSplitting
      (Submodule.span ℤ (Set.range A.row)) (Submodule.span ℤ (Set.range B.row))) :
    k * m ≤ M.rank * (k + m) := by
  have pair (d : Fin k → ℤ) (c : Fin m → ℤ) (hd : d ≠ 0) (hc : c ≠ 0) :
      (∑ i, d i • A.row i) ⬝ᵥ (∑ j, c j • B.row j) ≠ 0 := by
    rw [row_combination M A B a hfac]
    exact mul_ne_zero ha (hnd _ _ (intCast_nonzero hd) (intCast_nonzero hc))
  have one {n : ℕ} (pos : 0 < n) : (1 : Fin n → ℤ) ≠ 0 := fun h =>
    one_ne_zero (show (1 : ℤ) = 0 from congrFun h ⟨0, pos⟩)
  have left : LinearIndependent ℤ A.row := by
    refine Fintype.linearIndependent_iff.mpr fun d hd i => ?_
    by_contra hi
    apply pair d 1 (fun h => hi (congrFun h i)) (one hm)
    rw [hd, zero_dotProduct]
  have right : LinearIndependent ℤ B.row := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    by_contra hi
    apply pair 1 c (one hk) (fun h => hi (congrFun h i))
    rw [hc, dotProduct_zero]
  let X := Submodule.span ℤ (Set.range A.row)
  let Y := Submodule.span ℤ (Set.range B.row)
  have hX : X ≠ ⊥ :=
    X.ne_bot_iff.mpr ⟨_, Submodule.subset_span ⟨_, rfl⟩, left.ne_zero ⟨0, hk⟩⟩
  have hY : Y ≠ ⊥ :=
    Y.ne_bot_iff.mpr ⟨_, Submodule.subset_span ⟨_, rfl⟩, right.ne_zero ⟨0, hm⟩⟩
  have rkX : Module.finrank ℤ X = k := (finrank_span_eq_card left).trans (Fintype.card_fin k)
  have rkY : Module.finrank ℤ Y = m := (finrank_span_eq_card right).trans (Fintype.card_fin m)
  have : Module.Finite ℤ X := Module.Finite.span_of_finite ℤ (Set.finite_range A.row)
  have : Module.Finite ℤ Y := Module.Finite.span_of_finite ℤ (Set.finite_range B.row)
  rw [hr, ← rkX, ← rkY]
  apply lemma_4_1_proved X Y hX hY
  · intro x hx y hy hnx hny
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    exact pair d c (by rintro rfl; simp at hnx) (by rintro rfl; simp at hny)
  · rw [rkX, rkY]
    exact hW

end MetabelianNU
