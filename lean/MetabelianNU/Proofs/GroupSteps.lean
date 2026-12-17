-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Group-theoretic steps: Lemma 2.1, Corollary C (quotient), Lemma 6.2, last step of Theorem B

Proofs of the statements `lemma_2_1`, `cor_C_quotient`, `lemma_6_2_cyclic`, `lemma_6_2_group` and
`thm_B_final` of the paper statements file, under the names `*_proved`.
-/

@[expose] public section

namespace MetabelianNU

open scoped Pointwise

noncomputable section

/-! ## Derived series of a subgroup containing the commutator subgroup -/

/-- If `G^{[1]} ≤ F`, then `G^{[n+1]} ≤ F^{[n]}` (inside `G`). -/
theorem derivedSeries_succ_le_map_subtype {G : Type*} [Group G] (F : Subgroup G)
    (hF : derivedSeries G 1 ≤ F) (n : ℕ) :
    derivedSeries G (n + 1) ≤ (derivedSeries F n).map F.subtype := by
  induction n with
  | zero => simpa [Subgroup.map_top, Subgroup.range_subtype] using hF
  | succ n ih =>
    rw [derivedSeries_succ G (n + 1), derivedSeries_succ F n, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- A surjective homomorphism `f : A → B` whose kernel lies in a normal subgroup `NA`, with
`f(NA) = NB`, induces `A ⧸ NA ≃* B ⧸ NB`. -/
def quotientEquivOfSurjective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (NA : Subgroup A) [NA.Normal] (NB : Subgroup B) [NB.Normal]
    (hN : NA.map f = NB) (hker : f.ker ≤ NA) : A ⧸ NA ≃* B ⧸ NB :=
  MulEquiv.ofBijective (QuotientGroup.map NA NB f (hN ▸ Subgroup.le_comap_map f NA)) <| by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H a =>
        rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, ← hN] at hx
        obtain ⟨b, hb, hba⟩ := hx
        have hk : b⁻¹ * a ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hba, inv_mul_cancel]
        rw [QuotientGroup.eq_one_iff, show a = b * (b⁻¹ * a) by group]
        exact mul_mem hb (hker hk)
    · intro y
      induction y using QuotientGroup.induction_on with
      | H b =>
        obtain ⟨a, rfl⟩ := hf b
        exact ⟨a, rfl⟩

theorem quotientEquivOfSurjective_mk {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (NA : Subgroup A) [NA.Normal] (NB : Subgroup B) [NB.Normal]
    (hN : NA.map f = NB) (hker : f.ker ≤ NA) (a : A) :
    quotientEquivOfSurjective f hf NA NB hN hker (QuotientGroup.mk a) = QuotientGroup.mk (f a) :=
  rfl

/-- The kernel of `F → F.map π` (for `π : G → G ⧸ N`, `N ≤ M.map F.subtype`) lies in `M`. -/
theorem ker_subgroupMap_mk'_le {G : Type*} [Group G] (F : Subgroup G) (N : Subgroup G) [N.Normal]
    (M : Subgroup F) (hNM : N ≤ M.map F.subtype) :
    ((QuotientGroup.mk' N).subgroupMap F).ker ≤ M := by
  intro x hx
  have hx' : (x : G) ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    exact congrArg Subtype.val ((MonoidHom.mem_ker).mp hx)
  obtain ⟨y, hy, hyx⟩ := hNM hx'
  rwa [Subtype.ext hyx] at hy

/-- **Lemma 2.1**. -/
theorem lemma_2_1_proved {G : Type*} [Group G] (F : Subgroup G) (hF : derivedSeries G 1 ≤ F) :
    derivedSeries G 2 ≤ ⁅F, F⁆ ∧
    ∃ e : Abelianization F ≃* Abelianization (F.map (QuotientGroup.mk' (derivedSeries G 2))),
      ∀ x : F, e (Abelianization.of x) =
        Abelianization.of ⟨QuotientGroup.mk' (derivedSeries G 2) x, Subgroup.mem_map_of_mem _ x.2⟩ := by
  have h2 : derivedSeries G 2 ≤ (commutator F).map F.subtype := by
    have h := derivedSeries_succ_le_map_subtype F hF 1
    rw [derivedSeries_one] at h
    exact h
  refine ⟨h2.trans_eq (Subgroup.map_subtype_commutator F), ?_⟩
  set f := (QuotientGroup.mk' (derivedSeries G 2)).subgroupMap F with hfdef
  have hf : Function.Surjective f := MonoidHom.subgroupMap_surjective _ F
  have hN : (commutator F).map f = commutator (F.map (QuotientGroup.mk' (derivedSeries G 2))) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective f hf]
  exact ⟨quotientEquivOfSurjective f hf _ _ hN (ker_subgroupMap_mk'_le F _ _ h2), fun x => rfl⟩

/-- **Proof of Corollary C**, the identity `(Ũ₃)² = G_M²`. -/
theorem cor_C_quotient_proved {G : Type*} [Group G] (F : Subgroup G) (hF : derivedSeries G 1 ≤ F) :
    derivedSeries G 3 ≤ (derivedSeries F 2).map F.subtype ∧
    ∃ e : (F.map (QuotientGroup.mk' (derivedSeries G 3))) ⧸
          derivedSeries (F.map (QuotientGroup.mk' (derivedSeries G 3))) 2 ≃* F ⧸ derivedSeries F 2,
      ∀ x : F, e (QuotientGroup.mk
          ⟨QuotientGroup.mk' (derivedSeries G 3) x, Subgroup.mem_map_of_mem _ x.2⟩) =
        QuotientGroup.mk x := by
  have h3 := derivedSeries_succ_le_map_subtype F hF 2
  refine ⟨h3, ?_⟩
  set f := (QuotientGroup.mk' (derivedSeries G 3)).subgroupMap F with hfdef
  have hf : Function.Surjective f := MonoidHom.subgroupMap_surjective _ F
  refine ⟨(quotientEquivOfSurjective f hf _ _ (map_derivedSeries_eq hf 2)
    (ker_subgroupMap_mk'_le F _ _ h3)).symm, fun x => ?_⟩
  rw [MulEquiv.symm_apply_eq]
  rfl

/-! ## Lemma 6.2 -/

/-- In a finite abelian group of order divisible by the prime `q`, the subgroup of `q`-th powers has
index divisible by `q`. -/
theorem prime_dvd_index_range_powMonoidHom {G : Type*} [CommGroup G] [Finite G] {q : ℕ}
    (hq : q.Prime) (hqG : q ∣ Nat.card G) : q ∣ (powMonoidHom q : G →* G).range.index := by
  set f : G →* G := powMonoidHom q with hfdef
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqG
  have hgker : g ∈ f.ker := by
    rw [MonoidHom.mem_ker, hfdef, powMonoidHom_apply, ← hg, pow_orderOf_eq_one]
  have h1 : q ∣ Nat.card f.ker := hg ▸ Subgroup.orderOf_dvd_natCard _ hgker
  have h2 : Nat.card f.ker = f.range.index := by
    have hA := f.ker.card_mul_index
    have hB := f.range.card_mul_index
    rw [Subgroup.index_ker] at hA
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    have h := hA.trans hB.symm
    rw [mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left hpos h
  exact h2 ▸ h1

/-- **Proof of Lemma 6.2**, the residue group. -/
theorem lemma_6_2_cyclic_proved {Cg : Type*} [CommGroup Cg] [IsCyclic Cg] [Finite Cg]
    (S : Subgroup Cg) {q : ℕ} (hq : q.Prime) (hqC : q ∣ Nat.card Cg)
    (hS : ∀ s ∈ S, ∃ t, s = t ^ q) :
    q ∣ S.index := by
  have hle : S ≤ (powMonoidHom q : Cg →* Cg).range := by
    intro s hs
    obtain ⟨t, rfl⟩ := hS s hs
    exact ⟨t, rfl⟩
  exact (prime_dvd_index_range_powMonoidHom hq hqC).trans (Subgroup.index_dvd_of_le hle)

/-- A nonzero vector of an `𝔽_q`-vector space is sent to `1` by some additive map to `ZMod q`. -/
theorem exists_addMonoidHom_zmod_eq_one {W : Type*} [AddCommGroup W] (q : ℕ) [Fact q.Prime]
    [Module (ZMod q) W] {v : W} (hv : v ≠ 0) : ∃ ψ : W →+ ZMod q, ψ v = 1 := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod q) hv
  exact ⟨ψ.toAddMonoidHom, hψ⟩

/-- **Proof of Lemma 6.2**, the cyclic quotient of degree `q`. -/
theorem lemma_6_2_group_proved {G : Type*} [CommGroup G] [Finite G] (A : Subgroup G) {q : ℕ}
    (hq : q.Prime) (hA : q ∣ Nat.card A) (hidx : ¬ q ∣ A.index) :
    ∃ φ : G →* Multiplicative (ZMod q), Function.Surjective (φ.comp A.subtype) := by
  have : Fact q.Prime := ⟨hq⟩
  set P : Subgroup G := (powMonoidHom q : G →* G).range with hP
  have hqG : q ∣ Nat.card G := hA.trans (Subgroup.card_subgroup_dvd_card A)
  -- some element of `A` is not a `q`-th power
  obtain ⟨a, haA, haP⟩ : ∃ a ∈ A, a ∉ P := by
    by_contra hcon
    refine hidx ((prime_dvd_index_range_powMonoidHom hq hqG).trans (Subgroup.index_dvd_of_le ?_))
    intro b hb
    by_contra hbP
    exact hcon ⟨b, hb, hbP⟩
  -- `G ⧸ G^q` is an `𝔽_q`-vector space
  have htors : ∀ x : Additive (G ⧸ P), q • x = 0 := by
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
    rw [← ofMul_toMul x, ← hg, ← ofMul_pow, ← QuotientGroup.mk_pow,
      (QuotientGroup.eq_one_iff (N := P) (g ^ q)).mpr (MonoidHom.mem_range.mpr ⟨g, rfl⟩), ofMul_one]
  have hv0 : Additive.ofMul (QuotientGroup.mk a : G ⧸ P) ≠ 0 := by
    intro h
    exact haP ((QuotientGroup.eq_one_iff _).mp (ofMul_eq_zero.mp h))
  obtain ⟨ψ, hψ⟩ := @exists_addMonoidHom_zmod_eq_one _ _ q _ (AddCommGroup.zmodModule htors) _ hv0
  let φ : G →* Multiplicative (ZMod q) := AddMonoidHom.toMultiplicativeRight
    (ψ.comp (QuotientGroup.mk' P).toAdditive)
  have hφa : φ a = Multiplicative.ofAdd 1 := by
    simp only [φ, AddMonoidHom.toMultiplicativeRight_apply_apply, AddMonoidHom.coe_comp,
      MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul, QuotientGroup.mk'_apply]
    rw [hψ]
  refine ⟨φ, fun y => ⟨⟨a ^ (Multiplicative.toAdd y).val, A.pow_mem haA _⟩, ?_⟩⟩
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, map_pow, hφa, ← ofAdd_nsmul, nsmul_one,
    ZMod.natCast_zmod_val, ofAdd_toAdd]

/-! ## The last step of Theorem B -/

/-- **Proof of Theorem B**, the last step. -/
theorem thm_B_final_proved {Ω : Type*} [Field Ω] [CharZero Ω] [FiniteDimensional ℚ Ω]
    [IsGalois ℚ Ω] (K L : IntermediateField ℚ Ω) (g₀ : Ω ≃ₐ[ℚ] Ω)
    (h : ∀ g₁ g₂ : Ω ≃ₐ[ℚ] Ω,
      g₁⁻¹ * g₂ ∈ K.fixingSubgroup ↔ g₁⁻¹ * g₂ ∈ (MulAut.conj g₀) • L.fixingSubgroup) :
    K = L.map (g₀ : Ω →ₐ[ℚ] Ω) ∧ Nonempty (K ≃+* L) := by
  have hfix : K.fixingSubgroup = (L.map (g₀ : Ω →ₐ[ℚ] Ω)).fixingSubgroup := by
    rw [IsGalois.map_fixingSubgroup]
    ext σ
    simpa using h 1 σ
  have hKL : K = L.map (g₀ : Ω →ₐ[ℚ] Ω) := by
    calc K = IntermediateField.fixedField K.fixingSubgroup :=
          (IsGalois.fixedField_fixingSubgroup K).symm
      _ = IntermediateField.fixedField (L.map (g₀ : Ω →ₐ[ℚ] Ω)).fixingSubgroup := by rw [hfix]
      _ = L.map (g₀ : Ω →ₐ[ℚ] Ω) := IsGalois.fixedField_fixingSubgroup _
  exact ⟨hKL, ⟨((IntermediateField.equivOfEq hKL).trans
    (L.equivMap (g₀ : Ω →ₐ[ℚ] Ω)).symm).toRingEquiv⟩⟩

end

end MetabelianNU
