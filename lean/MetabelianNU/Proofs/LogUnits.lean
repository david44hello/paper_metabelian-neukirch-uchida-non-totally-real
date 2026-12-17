-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.LogUnits
import MetabelianNU.Proofs.Hecke

/-! # Descent of unit logarithms by the product of conjugates -/

public section
namespace MetabelianNU

variable {Ω F : Type*} [Field Ω] [CharZero Ω] [Field F]
    (H : Subgroup Gal(Ω/ℚ)) (L : Ω → F)

private theorem conjugate_unit {u : Ω} (hu : IntegralUnit u) (g : Gal(Ω/ℚ)) :
    IntegralUnit (g u) := by
  refine ⟨(map_ne_zero g).mpr hu.1, hu.2.1.map g, ?_⟩
  rw [← map_inv₀]
  exact hu.2.2.map g

private theorem norm_unit [Fintype H] {u : Ω} (hu : IntegralUnit u) :
    IntegralUnit (∏ h : H, h.val u) ∧
      (∏ h : H, h.val u) ∈ IntermediateField.fixedField H := by
  refine ⟨⟨Finset.prod_ne_zero_iff.mpr (fun h _ => (conjugate_unit hu h.val).1),
    IsIntegral.prod _ (fun h _ => (conjugate_unit hu h.val).2.1), ?_⟩, ?_⟩
  · rw [← Finset.prod_inv_distrib]
    exact IsIntegral.prod _ (fun h _ => (conjugate_unit hu h.val).2.2)
  · rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨g, hg⟩ : H)) (fun h => h.val u)

private theorem log_prod (hL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b)
    {ι : Type*} (u : ι → Ω) (hu : ∀ i, u i ≠ 0) (s : Finset ι) :
    L (∏ i ∈ s, u i) = ∑ i ∈ s, L (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hL 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    simpa using (add_left_cancel (show L 1 + L 1 = L 1 + 0 by rw [← h, add_zero]))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hL _ _ (hu i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hu j), ih]

private theorem lift_fixed_logs (w : Gal(Ω/ℚ) ⧸ H → F) (hw : w ∈ fixedLogs H L) :
    liftCoset H w ∈ ambientLogs L := by
  unfold fixedLogs at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨u, hu, _, eq⟩ := h
    exact Submodule.subset_span ⟨u, hu, eq⟩
  | zero => exact (ambientLogs L).zero_mem
  | add _ _ _ _ hx hy => exact (ambientLogs L).add_mem hx hy
  | smul a _ _ hx => exact (ambientLogs L).smul_mem a hx

private theorem avg_unit [Fintype H]
    (hL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b)
    {u : Ω} (hu : IntegralUnit u) :
    ∃ w ∈ fixedLogs H L, avgRight H (fun g => L (g u)) = liftCoset H w := by
  let n := ∏ h : H, h.val u
  obtain ⟨hn, hfix⟩ := norm_unit H hu
  let w : Gal(Ω/ℚ) ⧸ H → F := fun a => L (a.out n)
  have hw (g : Gal(Ω/ℚ)) : w (g : Gal(Ω/ℚ) ⧸ H) = L (g n) := by
    obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul H g
    have hinv : h.val n = n := (IntermediateField.mem_fixedField_iff H _).mp hfix _ h.property
    simp only [w, he, AlgEquiv.mul_apply, hinv]
  have hmem : w ∈ fixedLogs H L := Submodule.subset_span ⟨n, hn, hfix, hw⟩
  refine ⟨_, (fixedLogs H L).smul_mem (Fintype.card H : F)⁻¹ hmem, ?_⟩
  funext g
  simp only [avgRight, liftCoset, Pi.smul_apply, smul_eq_mul, hw, n, map_prod,
    AlgEquiv.mul_apply]
  rw [log_prod L hL (fun h : H => g (h.val u))
    (fun h => (map_ne_zero g).mpr (conjugate_unit hu h.val).1)]

private theorem avg_ambient_logs [Fintype H]
    (hL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b)
    (f : Gal(Ω/ℚ) → F) (hf : f ∈ ambientLogs L) :
    ∃ w ∈ fixedLogs H L, avgRight H f = liftCoset H w := by
  unfold ambientLogs at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨u, hu, eq⟩ := h
    rw [funext eq]
    exact avg_unit H L hL hu
  | zero => exact ⟨0, (fixedLogs H L).zero_mem, by ext; simp [avgRight, liftCoset]⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨v, hv, ev⟩ := ihf
    obtain ⟨w, hw, ew⟩ := ihg
    refine ⟨v + w, (fixedLogs H L).add_mem hv hw, ?_⟩
    change _ = liftCoset H v + liftCoset H w
    rw [← ev, ← ew]
    ext
    simp [avgRight, Finset.sum_add_distrib, mul_add]
  | smul a f _ ih =>
    obtain ⟨v, hv, ev⟩ := ih
    refine ⟨a • v, (fixedLogs H L).smul_mem a hv, ?_⟩
    change _ = a • liftCoset H v
    rw [← ev]
    ext
    simp only [avgRight, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- Lemma 4.2 for the actual logarithmic spans. The proof uses only additivity of
the logarithm on products of nonzero elements and works for any such map. -/
theorem lemma_4_2_units_proved [CharZero F] [Fintype Gal(Ω/ℚ)] [Fintype H]
    (hL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b) :
    ∀ w : Gal(Ω/ℚ) ⧸ H → F, liftCoset H w ∈ ambientLogs L ↔ w ∈ fixedLogs H L :=
  (lemma_4_2_proved H _ _ (lift_fixed_logs H L) (avg_ambient_logs H L hL)).2

end MetabelianNU
