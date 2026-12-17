-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Recovering subgroups and matching finite fibers -/

public section
namespace MetabelianNU

section

variable {G J : Type*} [Group G] [Finite G] {C : ℕ}

/-- A small family covering a subgroup has a member containing that subgroup. -/
theorem small_cover (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → C < p)
    (M : Subgroup G) (K : J → Subgroup G) (t : Finset J) (ht : t.card ≤ C)
    (cover : ∀ x ∈ M, ∃ j ∈ t, x ∈ K j) : ∃ j ∈ t, M ≤ K j := by
  classical
  let _ := Fintype.ofFinite G
  by_contra! h
  let members (H : Subgroup G) := (H : Set G).toFinset
  have size (H : Subgroup G) : (members H).card = Nat.card H := by
    simp [members, Nat.card_eq_fintype_card]
  have sub : members M ⊆ t.biUnion (fun j => members (K j ⊓ M)) := by
    intro x hx
    have hxM : x ∈ M := by simpa [members] using hx
    obtain ⟨j, hj, hxj⟩ := cover x hxM
    exact Finset.mem_biUnion.mpr ⟨j, hj, Set.mem_toFinset.mpr ⟨hxj, hxM⟩⟩
  have bound (j : J) (hj : j ∈ t) : (C + 1) * (members (K j ⊓ M)).card ≤ Nat.card M := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.relIndex_eq_one.mp (h j hj))
    have hlt := pmin p hp (hd.trans (((K j).relIndex_dvd_card M).trans M.card_subgroup_dvd_card))
    have hpos : 0 < (K j).relIndex M := Nat.pos_of_dvd_of_pos
      ((K j).relIndex_dvd_card M) Nat.card_pos
    rw [size]
    exact (Nat.mul_le_mul_right _ (Nat.le_trans hlt (Nat.le_of_dvd hpos hd))).trans_eq
      ((K j).relIndex_mul_card M)
  have hle : (C + 1) * Nat.card M ≤ C * Nat.card M := calc
    _ = (C + 1) * (members M).card := by rw [size]
    _ ≤ (C + 1) * ∑ j ∈ t, (members (K j ⊓ M)).card :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ j ∈ t, (C + 1) * (members (K j ⊓ M)).card := Finset.mul_sum ..
    _ ≤ ∑ _j ∈ t, Nat.card M := Finset.sum_le_sum bound
    _ = t.card * Nat.card M := by simp
    _ ≤ C * Nat.card M := Nat.mul_le_mul_right _ ht
  rw [Nat.add_one_mul] at hle
  exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.card_pos (α := M)))) hle

end

section

variable {G I J : Type*} [Group G] [Finite G] {C : ℕ}
  (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → C < p)
  (w : G → Subgroup G → ℕ) (hw : ∀ x H, 0 < w x H ↔ x ∈ H)

include pmin hw

private theorem find_container (H : I → Subgroup G) (K : J → Subgroup G)
    (s : Finset I) (t : Finset J) (ht : t.card ≤ C)
    (agree : ∀ x, (∑ i ∈ s, w x (H i)) = ∑ j ∈ t, w x (K j))
    (i : I) (hi : i ∈ s) : ∃ j ∈ t, H i ≤ K j := by
  apply small_cover pmin (H i) K t ht
  intro x hx
  have pos : 0 < ∑ a ∈ s, w x (H a) :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, (hw x _).mpr hx⟩
  rw [agree] at pos
  by_contra! hn
  have hz : (∑ j ∈ t, w x (K j)) = 0 :=
    Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_not_pos (mt (hw x _).mp (hn j hj))
  exact pos.ne' hz

open Classical in
private theorem weighted_multiplicity (H : I → Subgroup G) (K : J → Subgroup G)
    (s : Finset I) (t : Finset J) (hs : s.card ≤ C) (ht : t.card ≤ C)
    (agree : ∀ x, (∑ i ∈ s, w x (H i)) = ∑ j ∈ t, w x (K j))
    (A : Subgroup G) :
    (∑ i ∈ s, if H i = A then 1 else 0 : ℕ) =
      ∑ j ∈ t, if K j = A then 1 else 0 := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    have back := find_container pmin w hw K H t s hs (fun x => (agree x).symm)
    by_cases ne : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun a => Nat.card (H a)) ne
      obtain ⟨j, hj, hij⟩ := find_container pmin w hw H K s t ht agree i hi
      obtain ⟨b, hb, hjb⟩ := back j hj
      have heq := Subgroup.eq_of_le_of_card_ge hij
        ((Subgroup.card_le_of_le hjb).trans (hmax b hb))
      have match_rest : ∀ x, (∑ a ∈ s.erase i, w x (H a)) = ∑ b ∈ t.erase j, w x (K b) := by
        intro x
        have total := agree x
        rw [← s.add_sum_erase _ hi, ← t.add_sum_erase _ hj, heq] at total
        exact Nat.add_left_cancel total
      have hrec := ih (s.erase i) (Finset.erase_ssubset hi) (t.erase j)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hs)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans ht) match_rest
      rw [← s.add_sum_erase _ hi, ← t.add_sum_erase _ hj, heq, hrec]
    · have hempty : ¬t.Nonempty := fun ⟨j, hj⟩ =>
        let ⟨i, hi, _⟩ := back j hj
        ne ⟨i, hi⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.not_nonempty_iff_eq_empty.mp hempty]

/-- A positive weight on each subgroup, zero outside, determines a small multiset
from its pointwise sum. No equality of family sizes needs to be assumed. -/
theorem weighted_match [Fintype I] [Fintype J]
    (H : I → Subgroup G) (K : J → Subgroup G)
    (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (agree : ∀ x, (∑ i, w x (H i)) = ∑ j, w x (K j)) :
    ∃ e : I ≃ J, ∀ i, H i = K (e i) := by
  classical
  have he (A : Subgroup G) : Nonempty ({i // H i = A} ≃ {j // K j = A}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    exact weighted_multiplicity pmin w hw H K _ _ hi hj agree A
  let e := fun A => (he A).some
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end

section

variable {G I J : Type*} [CommGroup G] (F : Type*) [Field F]

private def actionMap (H : I → Subgroup G) (x : G) :
    (Cosets H → F) →ₗ[F] (Cosets H → F) where
  toFun := translate F H x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

open Classical in
private noncomputable def fixedCount (x : G) (A : Subgroup G) : ℕ :=
  if x ∈ A then Nat.card (G ⧸ A) else 0

variable [Finite G] [Fintype I] [Fintype J]

private theorem action_trace (H : I → Subgroup G) (x : G) :
    LinearMap.trace F _ (actionMap F H x) = ((∑ i, fixedCount x (H i) : ℕ) : F) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := fun i => Fintype.ofFinite (G ⧸ H i)
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Cosets H)),
    LinearMap.toMatrix_eq_toMatrix', Matrix.trace, Fintype.sum_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix'_apply]
  change (∑ y : G ⧸ H i,
    (Pi.single ⟨i, y⟩ (1 : F) : Cosets H → F)
      ⟨i, ((x⁻¹ : G) : G ⧸ H i) * y⟩) = _
  by_cases hx : x ∈ H i <;>
    simp [Pi.single_apply, mul_eq_right, QuotientGroup.eq_one_iff,
      fixedCount, hx, Nat.card_eq_fintype_card]

/-- Lemma 5.1. Over any field of characteristic zero, a small sum of coset
modules of a finite abelian group recovers its stabilizers with multiplicity.
We use traces on the group itself, so no extension of scalars is needed. -/
theorem coset_match [CharZero F] {C : ℕ}
    (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → C < p)
    (H : I → Subgroup G) (K : J → Subgroup G)
    (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : CosetEquivalent F H K) :
    ∃ e : I ≃ J, ∀ i, H i = K (e i) := by
  apply weighted_match pmin fixedCount _ H K hi hj
  · obtain ⟨e, he⟩ := iso
    intro x
    have hc : e.conj (actionMap F H x) = actionMap F K x := by
      apply LinearMap.ext
      intro v
      change e (translate F H x (e.symm v)) = translate F K x v
      rw [he, e.apply_symm_apply]
    have tr := LinearMap.trace_conj' (actionMap F H x) e
    rw [hc, action_trace, action_trace] at tr
    exact Nat.cast_injective (R := F) tr.symm
  · intro x A
    by_cases hx : x ∈ A <;> simp [fixedCount, hx, Nat.card_pos]

end

theorem lemma_5_1_proved {G I J : Type*} [CommGroup G] [Finite G] [Fintype I] [Fintype J]
    (F : Type*) [Field F] [CharZero F] {C : ℕ}
    (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → C < p)
    (H : I → Subgroup G) (K : J → Subgroup G) (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : CosetEquivalent F H K) : ∃ e : I ≃ J, ∀ i, H i = K (e i) := by
  exact coset_match F pmin H K hi hj iso

open scoped Classical in
theorem lemma_5_1_covering_proved {Δ : Type*} [Group Δ] [Finite Δ] {C k : ℕ}
    (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card Δ → C < p) (hk : k ≤ C)
    (A B : Fin k → Subgroup Δ)
    (hsum : ∀ x : Δ, (Finset.univ.filter fun i => x ∈ A i).card =
      (Finset.univ.filter fun j => x ∈ B j).card) :
    ∃ e : Fin k ≃ Fin k, ∀ i, A i = B (e i) := by
  apply weighted_match pmin (fun x H => if x ∈ H then 1 else 0) _ A B
    (by simpa using hk) (by simpa using hk)
  · intro x
    simpa only [Finset.card_filter] using hsum x
  · intro x H
    by_cases hx : x ∈ H <;> simp [hx]

theorem prop_5_2_compactness_proved {ι S : Type*} [Nonempty ι] [Preorder ι] [Finite S]
    (hdir : ∀ a b : ι, ∃ c, c ≤ a ∧ c ≤ b) (B : ι → Set S)
    (hmono : ∀ a b, a ≤ b → B a ⊆ B b) (hne : ∀ a, (B a).Nonempty) :
    (⋂ a, B a).Nonempty := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hdir' : Directed (· ⊇ ·) B := by
    intro a b
    obtain ⟨c, ha, hb⟩ := hdir a b
    exact ⟨c, hmono _ _ ha, hmono _ _ hb⟩
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hdir' hne
    (fun a => (B a).toFinite.isCompact) (fun a => isClosed_discrete (B a))

/-! ## Passing to the maximal pro-q quotients -/

section
variable {G : Type*} [CommGroup G] [TopologicalSpace G] {P : ℕ → Prop}

theorem supported_top (P : ℕ → Prop) : Supported P (⊤ : OpenSubgroup G) := by
  intro p hp hd
  rw [OpenSubgroup.toSubgroup_top, Subgroup.index_top] at hd
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

theorem supported_inf {U V : OpenSubgroup G} (hu : Supported P U) (hv : Supported P V) :
    Supported P (U ⊓ V) := by
  intro p hp hd
  rw [OpenSubgroup.toSubgroup_inf, Subgroup.index_inf] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact hu p hp (h.trans (Subgroup.relIndex_dvd_index_of_normal _ _))
  · exact hv p hp h

/-- A compactness argument common to the sets of matchings and the individual
coset fibers. The constraints only get stronger under refinement. -/
theorem supported_inter {X : Type*} [TopologicalSpace X]
    (sets : OpenSubgroup G → Set X) (mono : Monotone sets)
    (hne : ∀ U, Supported P U → (sets U).Nonempty)
    (hc : ∀ U, IsCompact (sets U)) (hcl : ∀ U, IsClosed (sets U)) :
    ∃ x, ∀ U, Supported P U → x ∈ sets U := by
  let S := {U : OpenSubgroup G // Supported P U}
  have : Nonempty S := ⟨⟨⊤, supported_top P⟩⟩
  have hd : Directed (· ⊇ ·) (fun U : S => sets U.val) := fun U V =>
    ⟨⟨U.val ⊓ V.val, supported_inf U.property V.property⟩,
      mono inf_le_left, mono inf_le_right⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    hd (fun U => hne _ U.property) (fun U => hc U.val) (fun U => hcl U.val)
  exact ⟨x, fun U hU => Set.mem_iInter.mp hx ⟨U, hU⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Inclusion of projected images at every finite level gives inclusion at the
intersection, using compactness only for the subgroup on the right. -/
private theorem residual_le {H K : Subgroup G} (hk : IsClosed (K : Set G))
    (le : ∀ U : OpenSubgroup G, Supported P U →
      H.map (QuotientGroup.mk' U.toSubgroup) ≤ K.map (QuotientGroup.mk' U.toSubgroup)) :
    H.map (QuotientGroup.mk' (residual G P)) ≤ K.map (QuotientGroup.mk' (residual G P)) := by
  rintro _ ⟨x, hx, rfl⟩
  let sets (U : OpenSubgroup G) := {y : G | y ∈ K ∧ y⁻¹ * x ∈ U}
  have hne (U : OpenSubgroup G) (hU : Supported P U) : (sets U).Nonempty := by
    obtain ⟨y, hy, heq⟩ := le U hU (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
    exact ⟨y, hy, QuotientGroup.eq.mp heq⟩
  have hcl (U : OpenSubgroup G) : IsClosed (sets U) :=
    hk.inter (U.isClosed.preimage (show Continuous fun y : G => y⁻¹ * x from
      continuous_id.inv.mul continuous_const))
  obtain ⟨y, hy⟩ := supported_inter sets
    (fun _ _ h _ hz => ⟨hz.1, h hz.2⟩) hne (fun U => (hcl U).isCompact) hcl
  refine ⟨y, (hy ⊤ (supported_top P)).1, QuotientGroup.eq.mpr ?_⟩
  exact Subgroup.mem_iInf.mpr fun U => (hy _ U.property).2

theorem residual_eq {H K : Subgroup G} (hh : IsClosed (H : Set G)) (hk : IsClosed (K : Set G))
    (eq : ∀ U : OpenSubgroup G, Supported P U →
      H.map (QuotientGroup.mk' U.toSubgroup) = K.map (QuotientGroup.mk' U.toSubgroup)) :
    H.map (QuotientGroup.mk' (residual G P)) = K.map (QuotientGroup.mk' (residual G P)) :=
  le_antisymm (residual_le hk fun U hu => (eq U hu).le)
    (residual_le hh fun U hu => (eq U hu).ge)

end

section

variable {G I J : Type*} [CommGroup G]

private theorem project_le {H K U V : Subgroup G} (h : U ≤ V)
    (incl : H.map (QuotientGroup.mk' U) ≤ K.map (QuotientGroup.mk' U)) :
    H.map (QuotientGroup.mk' V) ≤ K.map (QuotientGroup.mk' V) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := incl (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  exact ⟨y, hy, QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp hxy))⟩

variable [Fintype I] [Fintype J] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (F : Type*) [Field F] [CharZero F] {C : ℕ}

/-- The finite-level isomorphisms need no compatibility data. -/
theorem finite_match (H : I → Subgroup G) (K : J → Subgroup G)
    (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : ∀ U : OpenSubgroup G, Supported (C < ·) U →
      CosetEquivalent F (fun i => (H i).map (QuotientGroup.mk' U.toSubgroup))
        (fun j => (K j).map (QuotientGroup.mk' U.toSubgroup))) :
    ∃ e : I ≃ J, ∀ U : OpenSubgroup G, Supported (C < ·) U → ∀ i,
      (H i).map (QuotientGroup.mk' U.toSubgroup) =
      (K (e i)).map (QuotientGroup.mk' U.toSubgroup) := by
  let sets (U : OpenSubgroup G) := {e : I ≃ J | ∀ i,
    (H i).map (QuotientGroup.mk' U.toSubgroup) =
    (K (e i)).map (QuotientGroup.mk' U.toSubgroup)}
  have mono : Monotone sets := by
    intro U V h e he i
    exact le_antisymm (project_le h (he i).le) (project_le h (he i).ge)
  have hne (U : OpenSubgroup G) (hU : Supported (C < ·) U) : (sets U).Nonempty := by
    exact coset_match F (G := G ⧸ U.toSubgroup) hU _ _ hi hj (iso U hU)
  let _ : TopologicalSpace (I ≃ J) := ⊥
  have : DiscreteTopology (I ≃ J) := ⟨rfl⟩
  exact supported_inter sets mono hne (fun U => (sets U).toFinite.isCompact)
    (fun U => (sets U).toFinite.isClosed)

end

/-- Proposition 5.2, the group-theoretic step. After transporting both families
to one compact abelian group, finite coset modules recover a single matching
of the images in all maximal pro-q quotients for primes above the bound. -/
theorem prop_5_2_proved {G I J : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Fintype I] [Fintype J] (F : Type*) [Field F] [CharZero F] {C : ℕ}
    (H : I → Subgroup G) (K : J → Subgroup G)
    (hH : ∀ i, IsClosed (H i : Set G)) (hK : ∀ j, IsClosed (K j : Set G))
    (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : ∀ U : OpenSubgroup G, Supported (C < ·) U →
      CosetEquivalent F (fun i => (H i).map (QuotientGroup.mk' U.toSubgroup))
        (fun j => (K j).map (QuotientGroup.mk' U.toSubgroup))) :
    Fintype.card I = Fintype.card J ∧
      ∃ e : I ≃ J, ∀ q : ℕ, q.Prime → C < q → ∀ i,
        (H i).map (proQ G q) = (K (e i)).map (proQ G q) := by
  obtain ⟨e, he⟩ := finite_match F H K hi hj iso
  refine ⟨Fintype.card_congr e, e, ?_⟩
  intro q _ hq i
  apply residual_eq (hH i) (hK (e i))
  intro U hU
  exact he U (fun p hp hd => (hU p hp hd).symm ▸ hq) i

end MetabelianNU
