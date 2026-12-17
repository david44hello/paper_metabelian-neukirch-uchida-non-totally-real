-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Coset averaging and rational projection onto a subspace -/

public section
namespace MetabelianNU

theorem lemma_4_2_proved {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] {F : Type*}
    [Field F] [CharZero F] (V : Submodule F (G ⧸ H → F)) (Vt : Submodule F (G → F))
    (hV : ∀ w ∈ V, liftCoset H w ∈ Vt)
    (hVt : ∀ f ∈ Vt, ∃ w ∈ V, avgRight H f = liftCoset H w) :
    (∀ w : G ⧸ H → F, avgRight H (liftCoset H w) = liftCoset H w) ∧
    ∀ w : G ⧸ H → F, liftCoset H w ∈ Vt ↔ w ∈ V := by
  have avg (w : G ⧸ H → F) : avgRight H (liftCoset H w) = liftCoset H w := by
    funext g
    have hconst (h : H) : liftCoset H w (g * ↑h) = liftCoset H w g :=
      congrArg w (QuotientGroup.mk_mul_of_mem g h.property)
    have hc : (Fintype.card H : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [avgRight, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hc]
  refine ⟨avg, fun w => ⟨?_, hV w⟩⟩
  intro hw
  obtain ⟨v, hv, he⟩ := hVt _ hw
  rw [avg] at he
  have weq : w = v := by
    funext a
    simpa only [liftCoset, QuotientGroup.out_eq'] using congrFun he a.out
  exact weq.symm ▸ hv

/-- The projection of a coordinate vector onto a rational subspace is characterized
by how it pairs with vectors of the subspace. -/
private theorem represents_eval {ι : Type*} [Fintype ι]
    (K : Submodule ℚ (ι → ℚ)) (a : ι) :
    ∃ c₀ ∈ K, ∀ c ∈ K, c₀ ⬝ᵥ c = c a := by
  let pairing : K →ₗ[ℚ] Module.Dual ℚ K :=
    { toFun := fun x =>
        { toFun := fun y => x.val ⬝ᵥ y.val
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => smul_dotProduct _ _ _ }
  have inj : Function.Injective pairing := by
    apply (injective_iff_map_eq_zero pairing).mpr
    intro x hx
    exact Subtype.ext (dotProduct_self_eq_zero.mp
      (show x.val ⬝ᵥ x.val = 0 from LinearMap.congr_fun hx x))
  have surj : Function.Surjective pairing :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp inj
  obtain ⟨x, hx⟩ := surj ((LinearMap.proj a).comp K.subtype)
  exact ⟨x.val, x.property, fun c hc => LinearMap.congr_fun hx ⟨c, hc⟩⟩

theorem lemma_4_3_2_proved {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype (G ⧸ H)]
    {F : Type*} [Field F] [CharZero F] (Kq : Submodule ℚ (G ⧸ H → ℚ))
    (hK : ∀ g : G, ∀ c ∈ Kq, (fun y => c (g⁻¹ • y)) ∈ Kq)
    (V : Submodule F (G ⧸ H → F)) (Vt : Submodule F (G → F))
    (h42 : ∀ w, liftCoset H w ∈ Vt → w ∈ V)
    (hall : ∀ w : G ⧸ H → F, ∀ c ∈ Kq, heckeAct H c w ∈ Vt) :
    ∀ c ∈ Kq, (fun y => (c y : F)) ∈ V := by
  obtain ⟨c₀, hc₀, eval⟩ := represents_eval Kq ((1 : G) : G ⧸ H)
  intro c hc
  apply h42
  have he : heckeAct H c₀ (fun y => (c y : F)) = liftCoset H (fun y => (c y : F)) := by
    funext x
    have hshift : (fun y => c (x • y)) ∈ Kq := by simpa only [inv_inv] using hK x⁻¹ c hc
    have heval := eval _ hshift
    simpa [heckeAct, liftCoset, dotProduct, smul_eq_mul] using
      congrArg (fun z : ℚ => (z : F)) heval
  rw [← he]
  exact hall _ _ hc₀

end MetabelianNU
