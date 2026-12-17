-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.NumberTheory.NumberField.CMField

/-! # Restriction of isomorphisms of totally imaginary quadratic extensions -/

public section
namespace MetabelianNU

open NumberField

private theorem map_real {M N : Type*} [Field M] [Field N]
    (f : M ≃+* N) (x : maximalRealSubfield M) :
    f x ∈ maximalRealSubfield N :=
  fun φ => x.property (φ.comp f.toRingHom)

private noncomputable def restrictReal {M N : Type*} [Field M] [Field N]
    (f : M ≃+* N) : maximalRealSubfield M ≃+* maximalRealSubfield N where
  toFun x := ⟨f x, map_real f x⟩
  invFun y := ⟨f.symm y, map_real f.symm y⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

/-- The descent step in Corollary C. Every isomorphism of the two CM extensions
restricts to an isomorphism of the given base fields. -/
theorem cor_C_descent_proved (K L : Type*) [Field K] [Field L] [IsTotallyReal K] [IsTotallyReal L]
    {M N : Type*} [Field M] [Field N] [NumberField M] [NumberField N]
    [IsTotallyComplex M] [IsTotallyComplex N] [Algebra K M] [Algebra L N]
    [Algebra.IsQuadraticExtension K M] [Algebra.IsQuadraticExtension L N] (φ : M ≃+* N) :
    ∃ ψ : K ≃+* L, ∀ x, algebraMap L N (ψ x) = φ (algebraMap K M x) := by
  let a := CMExtension.equivMaximalRealSubfield K M
  let b := CMExtension.equivMaximalRealSubfield L N
  refine ⟨(a.trans (restrictReal φ)).trans b.symm, ?_⟩
  intro x
  exact CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply L N (restrictReal φ (a x))

open NumberField.InfinitePlace

theorem thm_A_degree_proved (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (h₁ : nrRealPlaces K = nrRealPlaces L) (h₂ : nrComplexPlaces K = nrComplexPlaces L) :
    Module.finrank ℚ K = Module.finrank ℚ L := by
  rw [← card_add_two_mul_card_eq_rank, ← card_add_two_mul_card_eq_rank, h₁, h₂]

theorem cor_C_signature_proved (N : Type*) [Field N] [NumberField N] (n : ℕ)
    (h₂ : nrComplexPlaces N = n) (hdeg : Module.finrank ℚ N = 2 * n) :
    nrRealPlaces N = 0 ∧ IsTotallyComplex N := by
  have h := card_add_two_mul_card_eq_rank N
  rw [h₂, hdeg] at h
  have hz : nrRealPlaces N = 0 := by omega
  exact ⟨hz, nrRealPlaces_eq_zero_iff.mp hz⟩

theorem cor_C_max_real_proved (M : Type*) [Field M] [NumberField M] [IsTotallyComplex M]
    (K : Subfield M) [IsTotallyReal K] [Algebra.IsQuadraticExtension K M] :
    (∀ E : Subfield M, IsTotallyReal E → E ≤ K) ∧ K = maximalRealSubfield M := by
  have h := CMExtension.eq_maximalRealSubfield M K
  exact ⟨fun E _ => (IsTotallyReal.le_maximalRealSubfield E).trans h.ge, h⟩

end MetabelianNU
