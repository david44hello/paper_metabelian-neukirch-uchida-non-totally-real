-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod

/-! # Reconstruction from the number of real places becoming complex -/

public section
namespace MetabelianNU

/-- Independent evaluations can realize any finite pattern, even when the
ambient character space is infinite-dimensional. -/
private theorem realize {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
    (c : Fin r → Module.Dual F V) (hc : LinearIndependent F c)
    (b : Fin r → F) : ∃ χ, ∀ i, c i χ = b i := by
  let forget : Module.Dual F V →ₗ[F] (V → F) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective forget := by
    intro f g he
    exact LinearMap.ext (congrFun he)
  have hf : LinearIndependent F (fun i x => c i x) :=
    hc.map' forget (LinearMap.ker_eq_bot.mpr hinj)
  have hspan := (span_flip_eq_top_iff_linearIndependent (f := fun i x => c i x)).mpr hf
  have h : LinearMap.range (LinearMap.pi c) = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range (LinearMap.pi c))]
    exact hspan
  obtain ⟨χ, hχ⟩ := LinearMap.range_eq_top.mp h b
  exact ⟨χ, fun i => congrFun hχ i⟩

private theorem bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

theorem thm_A_r1_max_proved {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    (c : Fin r → Module.Dual (ZMod 2) V) (hc : LinearIndependent (ZMod 2) c) :
    (∀ χ, onesCount c χ ≤ r) ∧ ∃ χ, onesCount c χ = r := by
  refine ⟨fun χ => ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (by simp)
  · obtain ⟨χ, hχ⟩ := realize c hc (fun _ => 1)
    exact ⟨χ, by simp [onesCount, hχ]⟩

theorem thm_A_hyperplane_proved {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    (c : Fin r → Module.Dual (ZMod 2) V) (χ₀ : V) (h₀ : onesCount c χ₀ = 1) :
    ∃ i, (c i χ₀ = 1 ∧ ∀ i', c i' χ₀ = 1 → i' = i) ∧
      ∀ χ, (c i χ = 0 ↔ onesCount c (χ + χ₀) = onesCount c χ + 1) := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h₀
  have sing (a : Fin r) : c a χ₀ = 1 ↔ a = i := by
    simpa using (show a ∈ Finset.univ.filter (fun j => c j χ₀ = 1) ↔
      a ∈ ({i} : Finset (Fin r)) by rw [hi])
  refine ⟨i, ⟨(sing i).mpr rfl, fun j hj => (sing j).mp hj⟩, ?_⟩
  intro χ
  have hs : (∑ j ∈ Finset.univ.erase i, if c j (χ + χ₀) = 1 then 1 else 0 : ℕ) =
      ∑ j ∈ Finset.univ.erase i, if c j χ = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hz := (bit (c j χ₀)).resolve_right (mt (sing j).mp (Finset.mem_erase.mp hj).1)
    rw [map_add, hz, add_zero]
  unfold onesCount
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase _ (fun j => if c j (χ + χ₀) = 1 then 1 else 0) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if c j χ = 1 then 1 else 0) (Finset.mem_univ i), hs,
    map_add, (sing i).mpr rfl]
  rcases bit (c i χ) with h | h <;>
    simp [h, show (1 : ZMod 2) + 1 = 0 by decide] <;> omega

theorem thm_A_2_proved {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V']
    [Module (ZMod 2) V'] {r r' : ℕ} (c : Fin r → Module.Dual (ZMod 2) V)
    (c' : Fin r' → Module.Dual (ZMod 2) V') (hc : LinearIndependent (ZMod 2) c)
    (hc' : LinearIndependent (ZMod 2) c') (τ : V ≃ₗ[ZMod 2] V')
    (hf : ∀ χ, onesCount c' (τ χ) = onesCount c χ) :
    r = r' ∧ ∃ σ : Fin r ≃ Fin r', ∀ i, (c' (σ i)).comp τ.toLinearMap = c i := by
  obtain ⟨hl, χ, hχ⟩ := thm_A_r1_max_proved c hc
  obtain ⟨hr, ψ, hψ⟩ := thm_A_r1_max_proved c' hc'
  have hrr : r = r' := by
    have hr' := hr (τ χ)
    rw [hf, hχ] at hr'
    have hl' := hl (τ.symm ψ)
    rw [← hf, τ.apply_symm_apply, hψ] at hl'
    exact le_antisymm hr' hl'
  have match_one (i : Fin r) : ∃ j, (c' j).comp τ.toLinearMap = c i := by
    obtain ⟨χ₀, hb⟩ := realize c hc (fun a => if a = i then 1 else 0)
    have h₀ : onesCount c χ₀ = 1 := by
      refine Finset.card_eq_one.mpr ⟨i, ?_⟩
      ext j
      simp [hb]
    obtain ⟨a, ha, hker⟩ := thm_A_hyperplane_proved c χ₀ h₀
    obtain ⟨j, _, hker'⟩ := thm_A_hyperplane_proved c' (τ χ₀) ((hf χ₀).trans h₀)
    have ha' : i = a := ha.2 i (by simp [hb])
    subst a
    refine ⟨j, LinearMap.ext fun x => ?_⟩
    change c' j (τ x) = c i x
    have he := hker' (τ x)
    rw [← map_add, hf, hf, ← hker] at he
    rcases bit (c' j (τ x)) with hj | hj <;> rcases bit (c i x) with hi | hi <;>
      simp [hj, hi] at he ⊢
  choose σ hσ using match_one
  have hinj : Function.Injective σ := by
    intro i j hij
    apply hc.injective
    rw [← hσ i, ← hσ j, hij]
  have bij := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, by simpa using hrr⟩
  exact ⟨hrr, Equiv.ofBijective σ bij, hσ⟩

end MetabelianNU
