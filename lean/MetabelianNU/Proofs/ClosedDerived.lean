-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.ClosedDerived
import MetabelianNU.Proofs.GroupSteps
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Closed derived quotients of subgroups in compact groups -/

public section
namespace MetabelianNU

open scoped commutatorElement

/-- Continuity of the commutator justifies closing the ordinary derived series. -/
theorem closedDerived_succ_proved {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) :
    closedDerived G (n + 1) = (⁅closedDerived G n, closedDerived G n⁆).topologicalClosure := by
  unfold closedDerived
  rw [derivedSeries_succ]
  apply le_antisymm
  · exact Subgroup.topologicalClosure_mono
      (Subgroup.commutator_mono (Subgroup.le_topologicalClosure _) (Subgroup.le_topologicalClosure _))
  · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    refine Subgroup.commutator_le.mpr ?_
    intro x hx y hy
    have hxy : (x, y) ∈ closure ((derivedSeries G n : Set G) ×ˢ (derivedSeries G n : Set G)) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have cont : Continuous (fun z : G × G => ⁅z.1, z.2⁆) := by
      simp only [commutatorElement_def]
      fun_prop
    exact map_mem_closure (t := (⁅derivedSeries G n, derivedSeries G n⁆ : Subgroup G))
      cont hxy
      (fun _ hz => Subgroup.commutator_mem_commutator hz.1 hz.2)

private theorem map_closed {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [T2Space B] (f : A →* B) (hc : Continuous f) (H : Subgroup A) :
    H.topologicalClosure.map f = (H.map f).topologicalClosure := by
  rw [SetLike.ext'_iff, Subgroup.coe_map, Subgroup.topologicalClosure_coe,
    Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  exact image_closure_of_isCompact isClosed_closure.isCompact hc.continuousOn

private theorem continuous_quotient_equiv {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [T2Space B] (f : A →* B) (hc : Continuous f)
    (hf : Function.Surjective f) (n : ℕ) (hk : f.ker ≤ closedDerived A n) :
    ∃ e : (A ⧸ closedDerived A n) ≃ₜ* (B ⧸ closedDerived B n),
      ∀ x : A, e (QuotientGroup.mk x) = QuotientGroup.mk (f x) := by
  have hm : (closedDerived A n).map f = closedDerived B n := by
    unfold closedDerived
    rw [map_closed f hc, map_derivedSeries_eq hf]
  have : IsClosed (closedDerived B n : Set B) := Subgroup.isClosed_topologicalClosure _
  let e := quotientEquivOfSurjective f hf _ _ hm hk
  have hd : Continuous e.toEquiv := by
    apply (QuotientGroup.isQuotientMap_mk (closedDerived A n)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp hc
  exact ⟨⟨e, hd, hd.continuous_symm_of_equiv_compact_to_t2⟩, fun x => rfl⟩

/-- The projection induces an isomorphism on n-step quotients of a closed
subgroup above the commutator. The cases n = 1 and n = 2 give the quotient
identities for Lemma 2.1 and the proof of Corollary C. -/
theorem lemma_2_1_topological_proved {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (F : Subgroup G)
    (hc : IsClosed (F : Set G)) (hF : closedDerived G 1 ≤ F) (n : ℕ) :
    closedDerived G (n + 1) ≤ (closedDerived F n).map F.subtype ∧
      ∃ e : (F ⧸ closedDerived F n) ≃ₜ*
          (solvableImage F (n + 1) ⧸ closedDerived (solvableImage F (n + 1)) n),
        ∀ x : F, e (QuotientGroup.mk x) =
          QuotientGroup.mk ((QuotientGroup.mk' (closedDerived G (n + 1))).subgroupMap F x) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hc.isCompact
  have : IsClosed (closedDerived G (n + 1) : Set G) := Subgroup.isClosed_topologicalClosure _
  have hg : derivedSeries G 1 ≤ F := (Subgroup.le_topologicalClosure _).trans hF
  have hle : closedDerived G (n + 1) ≤ (closedDerived F n).map F.subtype := by
    unfold closedDerived
    rw [map_closed F.subtype continuous_subtype_val]
    exact Subgroup.topologicalClosure_mono (derivedSeries_succ_le_map_subtype F hg n)
  let f := (QuotientGroup.mk' (closedDerived G (n + 1))).subgroupMap F
  have hcont : Continuous f :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  exact ⟨hle, continuous_quotient_equiv f hcont (MonoidHom.subgroupMap_surjective _ F)
    n (ker_subgroupMap_mk'_le F _ _ hle)⟩

end MetabelianNU
