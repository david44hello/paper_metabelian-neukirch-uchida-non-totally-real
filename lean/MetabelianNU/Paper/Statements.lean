-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import MetabelianNU.Proofs.ClosedDerived
public import MetabelianNU.Proofs.LogUnits
public import MetabelianNU.Proofs.Matrix
public import MetabelianNU.Proofs.GroupSteps
public import MetabelianNU.Defs.LogUnits
public import MetabelianNU.Defs.ClosedDerived
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MetabelianNU.Proofs.Recognition
public import MetabelianNU.Proofs.RankBound
public import MetabelianNU.Proofs.Hecke
public import MetabelianNU.Proofs.CMDescent
public import MetabelianNU.Proofs.RealPlaces
public import MetabelianNU.Proofs.Arith
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Paper statements for "The Metabelian Neukirch–Uchida Theorem for Non-Totally-Real Number Fields"

One declaration per formalized claim, named by the lemma, proposition, theorem or proof step of the
paper.

The paper's Theorems A and B and Corollary C are statements about the maximal `m`-step solvable
quotients of absolute Galois groups of number fields. Their proofs rest on class field theory, Galois
cohomology of number fields and multivariable Iwasawa theory [NSW08], the Chebotarev
density theorem, `ℓ`-adic transcendence [Wal81] and Bauer's theorem [Bau16]. Those parts are not
formalized here.

The declarations below are the group-theoretic, linear-algebraic and combinatorial steps of the
proofs, stated for the objects the paper reduces them to:

* §2.1 and §6: the derived series of a group and a subgroup containing its commutator subgroup
  (Lemma 2.1 and the identity `(Ũ₃)² = G_M²` in the proof of Corollary C), for abstract groups with the
  algebraic derived series;
* §2.2: the weight-separation step in the proof of Lemma 2.2(1);
* §2.4: the `𝔽₂`-linear algebra by which `f_K` determines `r₁(K)` and the real-place conjugations
  (Theorem A), and the degree count `[K : ℚ] = r₁ + 2 r₂`;
* §4: Lemma 4.1 given the conclusion of [Wal81, Théorème 1.1.p] for the paper's lattices, its
  numerical consequences used in Theorem 4.4, and Lemmas 4.2 and 4.3(2) in linear-algebra form;
* §5: Lemma 5.1, its subgroup-covering argument, and the finite-intersection step of Proposition 5.2;
* §6: the finite-group step of Lemma 6.2, the Galois-theoretic last step of Theorem B, and the CM
  descent of Corollary C.
-/

@[expose] public section

namespace MetabelianNU

open NumberField NumberField.InfinitePlace
open scoped Pointwise

/-! ## §2.1 and §6: derived series -/

/-- **Lemma 2.1**, group-theoretic content for abstract groups: if a subgroup
`F` of `G` contains the commutator subgroup `G^{[1]}`, then `G^{[2]} ⊆ [F, F]`, and the projection
`G → G / G^{[2]}` induces an isomorphism `F^ab ≅ (F G^{[2]} / G^{[2]})^ab` sending the class of `x ∈ F`
to the class of its image (hence equivariant for conjugation by `G`). -/
theorem lemma_2_1 {G : Type*} [Group G] (F : Subgroup G) (hF : derivedSeries G 1 ≤ F) :
    derivedSeries G 2 ≤ ⁅F, F⁆ ∧
    ∃ e : Abelianization F ≃* Abelianization (F.map (QuotientGroup.mk' (derivedSeries G 2))),
      ∀ x : F, e (Abelianization.of x) =
        Abelianization.of ⟨QuotientGroup.mk' (derivedSeries G 2) x, Subgroup.mem_map_of_mem _ x.2⟩ :=
  lemma_2_1_proved F hF

/-- **Proof of Corollary C**, the identity `(Ũ₃)² = G_M²`, for abstract groups:
if `G^{[1]} ⊆ F` then `G^{[3]} ⊆ F^{[2]}`, and the maximal `2`-step solvable quotient of the image of
`F` in `G / G^{[3]}` is `F / F^{[2]}`, via the map induced by the projection. -/
theorem cor_C_quotient {G : Type*} [Group G] (F : Subgroup G) (hF : derivedSeries G 1 ≤ F) :
    derivedSeries G 3 ≤ (derivedSeries F 2).map F.subtype ∧
    ∃ e : (F.map (QuotientGroup.mk' (derivedSeries G 3))) ⧸
          derivedSeries (F.map (QuotientGroup.mk' (derivedSeries G 3))) 2 ≃* F ⧸ derivedSeries F 2,
      ∀ x : F, e (QuotientGroup.mk
          ⟨QuotientGroup.mk' (derivedSeries G 3) x, Subgroup.mem_map_of_mem _ x.2⟩) =
        QuotientGroup.mk x :=
  cor_C_quotient_proved F hF

/-- **Notation** (§1), the closed derived series: `closedDerived G n`, the closure of the `n`-th
algebraic derived subgroup, satisfies the paper's recursion
`G^{[n+1]} = closure [G^{[n]}, G^{[n]}]`. -/
theorem closedDerived_succ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) :
    closedDerived G (n + 1) = (⁅closedDerived G n, closedDerived G n⁆).topologicalClosure :=
  closedDerived_succ_proved n

/-- **Lemma 2.1** and the identity `(Ũ₃)² = G_M²` of the proof of Corollary C, for compact Hausdorff
groups with the closed derived series: if `F` is a closed subgroup containing `G^{[1]}`, then
`G^{[n+1]} ⊆ F^{[n]}`, and the projection `G → G/G^{[n+1]}` induces an isomorphism of topological groups
from `F/F^{[n]}` onto the maximal `n`-step solvable quotient of the image of `F` (`n = 1`: Lemma 2.1;
`n = 2`: Corollary C). -/
theorem lemma_2_1_topological {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (F : Subgroup G)
    (hc : IsClosed (F : Set G)) (hF : closedDerived G 1 ≤ F) (n : ℕ) :
    closedDerived G (n + 1) ≤ (closedDerived F n).map F.subtype ∧
      ∃ e : (F ⧸ closedDerived F n) ≃ₜ*
          (solvableImage F (n + 1) ⧸ closedDerived (solvableImage F (n + 1)) n),
        ∀ x : F, e (QuotientGroup.mk x) =
          QuotientGroup.mk ((QuotientGroup.mk' (closedDerived G (n + 1))).subgroupMap F x) :=
  lemma_2_1_topological_proved F hc hF n

/-! ## §2.2: the weight-separation step of Lemma 2.2(1) -/

/-- **Proof of Lemma 2.2(1)**, the choice of `e*` and of the weights `ℓ^{k_j}`:
a nonempty set `S ⊆ ℕ^d` has an element `e*` that is minimal when the coordinates are compared from the
last one down (at the largest index where `e ≠ e*` differ, `e*` is smaller); weights with
`k₁ = 0 < k₂ < ⋯ < k_d` and `ℓ^{k_j} > ∑_{m < j} ℓ^{k_m} e*_m` exist; and for every such choice the weighted sum
`D = ∑ ℓ^{k_m} e*_m` is attained on `S` uniquely at `e*`. -/
theorem lemma_2_2_weight_separation {d : ℕ} (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Set (Fin d → ℕ))
    (hS : S.Nonempty) :
    ∃ estar ∈ S,
      (∀ e ∈ S, e ≠ estar → ∃ j, estar j < e j ∧ ∀ m, j < m → e m = estar m) ∧
      (∃ k : Fin d → ℕ, (∀ h : 0 < d, k ⟨0, h⟩ = 0) ∧ StrictMono k ∧
        ∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j) ∧
      ∀ k : Fin d → ℕ, (∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j) →
        ∀ e ∈ S, e ≠ estar → ∑ m, ℓ ^ k m * estar m < ∑ m, ℓ ^ k m * e m :=
  lemma_2_2_weight_separation_proved ℓ hℓ S hS

/-! ## §2.4: Theorem A, the `𝔽₂`-linear algebra of the real places -/

/-- **Proof of Theorem A(1)**, `r₁(K) = max_χ f_K(χ)`: for linearly independent
functionals `c₁, …, c_r` on an `𝔽₂`-vector space (the evaluations `χ ↦ χ(c_v)` at the real places),
`f(χ) = #{i | c_i(χ) = 1}` is at most `r` and takes the value `r`. -/
theorem thm_A_r1_max {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    (c : Fin r → Module.Dual (ZMod 2) V) (hc : LinearIndependent (ZMod 2) c) :
    (∀ χ, onesCount c χ ≤ r) ∧ ∃ χ, onesCount c χ = r :=
  thm_A_r1_max_proved c hc

/-- **Proof of Theorem A(2)**, the hyperplane `c_v^⊥`: if `f(χ₀) = 1`, exactly one
`c_i` takes the value `1` at `χ₀`, and its kernel is `{χ | f(χ + χ₀) = f(χ) + 1}`. -/
theorem thm_A_hyperplane {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    (c : Fin r → Module.Dual (ZMod 2) V) (χ₀ : V) (h₀ : onesCount c χ₀ = 1) :
    ∃ i, (c i χ₀ = 1 ∧ ∀ i', c i' χ₀ = 1 → i' = i) ∧
      ∀ χ, (c i χ = 0 ↔ onesCount c (χ + χ₀) = onesCount c χ + 1) :=
  thm_A_hyperplane_proved c χ₀ h₀

/-- **Theorem A(2)** and the equality `r₁(K) = r₁(L)` of Theorem A(1), in their `𝔽₂`-linear form
: if a linear isomorphism `τ` carries `f_K` to `f_L`, then the two families of
real-place functionals have the same size and `τ` matches them bijectively (`c'_{σ(i)} ∘ τ = c_i`). -/
theorem thm_A_2 {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V']
    [Module (ZMod 2) V'] {r r' : ℕ} (c : Fin r → Module.Dual (ZMod 2) V)
    (c' : Fin r' → Module.Dual (ZMod 2) V') (hc : LinearIndependent (ZMod 2) c)
    (hc' : LinearIndependent (ZMod 2) c') (τ : V ≃ₗ[ZMod 2] V')
    (hf : ∀ χ, onesCount c' (τ χ) = onesCount c χ) :
    r = r' ∧ ∃ σ : Fin r ≃ Fin r', ∀ i, (c' (σ i)).comp τ.toLinearMap = c i :=
  thm_A_2_proved c c' hc hc' τ hf

/-- **Theorem A(1)**, the degree: number fields with the same numbers of real and of
complex places have the same degree, `[K : ℚ] = r₁ + 2 r₂`. -/
theorem thm_A_degree (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    (h₁ : nrRealPlaces K = nrRealPlaces L) (h₂ : nrComplexPlaces K = nrComplexPlaces L) :
    Module.finrank ℚ K = Module.finrank ℚ L :=
  thm_A_degree_proved K L h₁ h₂

/-! ## §4: Waldschmidt's rank bound and the Hecke idempotents -/

/-- **Lemma 4.1** in lattice form, given the conclusion of [Wal81, Théorème 1.1.p] for the paper's
lattices: let `X, Y ⊆ F^R` be nonzero finitely generated `ℤ`-lattices of ranks `k, m` with no nonzero
`x ∈ X`, `y ∈ Y` orthogonal (condition (4.1)); if `km > R (k + m)` yields Waldschmidt's splitting
(`R` the ambient dimension, the rank of the factorized matrix), then `R (k + m) ≥ km`. -/
theorem lemma_4_1 {F : Type*} [Field F] {R : ℕ} (X Y : Submodule ℤ (Fin R → F))
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (hnd : ∀ x ∈ X, ∀ y ∈ Y, x ≠ 0 → y ≠ 0 → x ⬝ᵥ y ≠ 0)
    (hW : R * (Module.finrank ℤ X + Module.finrank ℤ Y) < Module.finrank ℤ X * Module.finrank ℤ Y →
        WaldschmidtSplitting X Y) :
    Module.finrank ℤ X * Module.finrank ℤ Y ≤ R * (Module.finrank ℤ X + Module.finrank ℤ Y) :=
  lemma_4_1_proved X Y hX hY hnd hW

/-- **Lemma 4.1** in matrix form: let `M` be a `k × m` matrix (`k, m ≥ 1`) over a field `F` of
characteristic `0`, of rank `R`, with a factorization `A Bᵀ = a M` (`a ≠ 0`) through `F^R`, such that
`dᵀ M c ≠ 0` for all nonzero rational `d, c` (condition (4.1)). If `km > R (k + m)` yields Waldschmidt's
splitting [Wal81, Théorème 1.1.p] for the lattices spanned by the rows of `A` and of `B`, then
`rank M ≥ km/(k + m)`. -/
theorem lemma_4_1_matrix {F : Type*} [Field F] [CharZero F] {k m R : ℕ}
    (hk : 0 < k) (hm : 0 < m) (M : Matrix (Fin k) (Fin m) F) (hr : M.rank = R)
    (A : Matrix (Fin k) (Fin R) F) (B : Matrix (Fin m) (Fin R) F)
    (a : F) (ha : a ≠ 0) (hfac : A * B.transpose = a • M)
    (hnd : ∀ d : Fin k → ℚ, ∀ c : Fin m → ℚ, d ≠ 0 → c ≠ 0 →
      (∑ i, ∑ j, (d i : F) * (c j : F) * M i j) ≠ 0)
    (hW : R * (k + m) < k * m → WaldschmidtSplitting
      (Submodule.span ℤ (Set.range A.row)) (Submodule.span ℤ (Set.range B.row))) :
    k * m ≤ M.rank * (k + m) :=
  lemma_4_1_matrix_proved hk hm M hr A B a ha hfac hnd hW

/-- **Lemma 4.2** for the logarithmic spans of units: let `Ω` be a field of characteristic `0` with
finite automorphism group `G = Gal(Ω/ℚ)`, `H ≤ G`, and `L : Ω → F` additive on products of nonzero
elements (such as an `ℓ`-adic logarithm after an embedding). With `Ṽ` the span of the vectors
`(L(g u))_{g ∈ G}` over the units `u` of the integers of `Ω`, and `V` the span of `(L(g u))_{gH ∈ G/H}`
over those units fixed by `H`, `ι(w) ∈ Ṽ` exactly when `w ∈ V`. -/
theorem lemma_4_2_units {Ω F : Type*} [Field Ω] [CharZero Ω] [Field F]
    (H : Subgroup Gal(Ω/ℚ)) (L : Ω → F) [CharZero F] [Fintype Gal(Ω/ℚ)] [Fintype H]
    (hL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a * b) = L a + L b) :
    ∀ w : Gal(Ω/ℚ) ⧸ H → F, liftCoset H w ∈ ambientLogs L ↔ w ∈ fixedLogs H L :=
  lemma_4_2_units_proved H L hL

/-- **Lemma 4.1, "In particular"**: if `R ≥ km/(k + m)` and `R ≤ m - t` with
`t ≥ 1`, then `k ≤ m (m - t)/t`. -/
theorem lemma_4_1_particular (k m R t : ℕ) (h : k * m ≤ R * (k + m)) (hR : R + t ≤ m)
    (ht : 1 ≤ t) : t * k ≤ m * (m - t) :=
  lemma_4_1_particular_proved k m R t h hR ht

/-- **Lemma 4.2** in linear-algebra form: `π_H ∘ ι = id`; and if `ι(V) ⊆ Ṽ`
and `π_H(Ṽ) ⊆ ι(V)` (the facts on `ℓ`-adic logarithms of units used in the paper's proof, taken
here as hypotheses), then `ι(w) ∈ Ṽ` exactly when `w ∈ V`. -/
theorem lemma_4_2 {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] {F : Type*}
    [Field F] [CharZero F] (V : Submodule F (G ⧸ H → F)) (Vt : Submodule F (G → F))
    (hV : ∀ w ∈ V, liftCoset H w ∈ Vt)
    (hVt : ∀ f ∈ Vt, ∃ w ∈ V, avgRight H f = liftCoset H w) :
    (∀ w : G ⧸ H → F, avgRight H (liftCoset H w) = liftCoset H w) ∧
    ∀ w : G ⧸ H → F, liftCoset H w ∈ Vt ↔ w ∈ V :=
  lemma_4_2_proved H V Vt hV hVt

/-- **Lemma 4.3(2)** in linear-algebra form: let `K ⊆ ℚ[G/H]` be a `G`-stable
subspace (such as `K_{H,D} = ker Φ_{H,D}`), `V ⊆ F[G/H]`, `Ṽ ⊆ F[G]` with the conclusion of Lemma 4.2
(`ι(w) ∈ Ṽ → w ∈ V`). If `ι(w) · γ_c ∈ Ṽ` for every `w` and every `c ∈ K` (that is, `W_{H,D} = W`),
then `K ⊗ F ⊆ V`. -/
theorem lemma_4_3_2 {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype (G ⧸ H)]
    {F : Type*} [Field F] [CharZero F] (Kq : Submodule ℚ (G ⧸ H → ℚ))
    (hK : ∀ g : G, ∀ c ∈ Kq, (fun y => c (g⁻¹ • y)) ∈ Kq)
    (V : Submodule F (G ⧸ H → F)) (Vt : Submodule F (G → F))
    (h42 : ∀ w, liftCoset H w ∈ Vt → w ∈ V)
    (hall : ∀ w : G ⧸ H → F, ∀ c ∈ Kq, heckeAct H c w ∈ Vt) :
    ∀ c ∈ Kq, (fun y => (c y : F)) ∈ V :=
  lemma_4_3_2_proved H Kq hK V Vt h42 hall

/-- **Proof of Theorem 4.4(1)**, the count: if `2 ≤ r ≤ m ≤ n`, the rank `R`
satisfies `R ≤ m - (r - 1)`, and `R ≥ km/(k + m)` (Lemma 4.1), then `k ≤ m (m - 1) ≤ n (n - 1)`. -/
theorem thm_4_4_1_bound (n m r k R : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hR : R + (r - 1) ≤ m) (h : k * m ≤ R * (k + m)) :
    k ≤ m * (m - 1) ∧ m * (m - 1) ≤ n * (n - 1) :=
  thm_4_4_1_bound_proved n m r k R hr hrm hmn hR h

/-- **Proof of Theorem 4.4(2)**, the count: if the `k × n` matrix has rank
`R ≤ n - 1` and `R ≥ kn/(k + n)` (Lemma 4.1), then `k ≤ n (n - 1)`. -/
theorem thm_4_4_2_bound (n k R : ℕ) (hR : R + 1 ≤ n) (h : k * n ≤ R * (k + n)) :
    k ≤ n * (n - 1) :=
  thm_4_4_2_bound_proved n k R hR h

/-! ## §5: subgroup-covering uniqueness and the compactness step -/

/-- **Lemma 5.1**: let `G` be a finite abelian group all of whose prime divisors
exceed `C`, `F` a field of characteristic `0`, and `(H_i)_{i ∈ I}`, `(K_j)_{j ∈ J}` families of at most
`C` subgroups. If `⨁ Ind_{H_i}^G F ≅ ⨁ Ind_{K_j}^G F` as `F[G]`-modules, the two families agree up to
a bijection of the indices (so they are equal as multisets). -/
theorem lemma_5_1 {G I J : Type*} [CommGroup G] [Finite G] [Fintype I] [Fintype J]
    (F : Type*) [Field F] [CharZero F] {C : ℕ}
    (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → C < p)
    (H : I → Subgroup G) (K : J → Subgroup G) (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : CosetEquivalent F H K) : ∃ e : I ≃ J, ∀ i, H i = K (e i) :=
  lemma_5_1_proved F pmin H K hi hj iso

open scoped Classical in
/-- **Proof of Lemma 5.1**, the covering argument: in a finite group all of whose
prime divisors exceed `C`, two families of `k ≤ C` subgroups with the same indicator sums
`∑ 1_{A_i} = ∑ 1_{B_j}` agree up to a permutation. -/
theorem lemma_5_1_covering {Δ : Type*} [Group Δ] [Finite Δ] {C k : ℕ}
    (pmin : ∀ p : ℕ, p.Prime → p ∣ Nat.card Δ → C < p) (hk : k ≤ C)
    (A B : Fin k → Subgroup Δ)
    (hsum : ∀ x : Δ, (Finset.univ.filter fun i => x ∈ A i).card =
      (Finset.univ.filter fun j => x ∈ B j).card) :
    ∃ e : Fin k ≃ Fin k, ∀ i, A i = B (e i) :=
  lemma_5_1_covering_proved pmin hk A B hsum

/-- **Proof of Proposition 5.2**, the finite-intersection compactness step: a
downward-directed family of nonempty subsets `B(U)` of a finite set, monotone in `U`, has nonempty
intersection. -/
theorem prop_5_2_compactness {ι S : Type*} [Nonempty ι] [Preorder ι] [Finite S]
    (hdir : ∀ a b : ι, ∃ c, c ≤ a ∧ c ≤ b) (B : ι → Set S)
    (hmono : ∀ a b, a ≤ b → B a ⊆ B b) (hne : ∀ a, (B a).Nonempty) :
    (⋂ a, B a).Nonempty :=
  prop_5_2_compactness_proved hdir B hmono hne

/-- **Proposition 5.2**, the matching, in group-theoretic form, given the isomorphisms (3.4) and the
bounds of Theorem 4.4(1): let `G` be a compact abelian group (`B_L`, with the decomposition groups of
`K` transported by `τ₁`) and `(H_i)_{i ∈ I}`, `(K_j)_{j ∈ J}` families of at most `C` closed subgroups.
If for every open subgroup `U` whose index has all prime divisors `> C` the modules
`⨁ Ind_{H_i U/U}^{G/U} F` and `⨁ Ind_{K_j U/U}^{G/U} F` are isomorphic, then the families have the same
size and ONE bijection `φ` gives `H_i^{(q)} = K_{φ(i)}^{(q)}` in the maximal pro-`q` quotient for every
prime `q > C` (display (5.1)). -/
theorem prop_5_2 {G I J : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Fintype I] [Fintype J] (F : Type*) [Field F] [CharZero F] {C : ℕ}
    (H : I → Subgroup G) (K : J → Subgroup G)
    (hH : ∀ i, IsClosed (H i : Set G)) (hK : ∀ j, IsClosed (K j : Set G))
    (hi : Fintype.card I ≤ C) (hj : Fintype.card J ≤ C)
    (iso : ∀ U : OpenSubgroup G, Supported (C < ·) U →
      CosetEquivalent F (fun i => (H i).map (QuotientGroup.mk' U.toSubgroup))
        (fun j => (K j).map (QuotientGroup.mk' U.toSubgroup))) :
    Fintype.card I = Fintype.card J ∧
      ∃ e : I ≃ J, ∀ q : ℕ, q.Prime → C < q → ∀ i,
        (H i).map (proQ G q) = (K (e i)).map (proQ G q) :=
  prop_5_2_proved F H K hH hK hi hj iso

/-! ## §6: Lemma 6.2, the last step of Theorem B, and Corollary C -/

/-- **Proof of Lemma 6.2**, the residue group: in a finite cyclic group whose order is
divisible by the prime `q`, a subgroup made of `q`-th powers has index divisible by `q`. -/
theorem lemma_6_2_cyclic {Cg : Type*} [CommGroup Cg] [IsCyclic Cg] [Finite Cg] (S : Subgroup Cg)
    {q : ℕ} (hq : q.Prime) (hqC : q ∣ Nat.card Cg) (hS : ∀ s ∈ S, ∃ t, s = t ^ q) :
    q ∣ S.index :=
  lemma_6_2_cyclic_proved S hq hqC hS

/-- **Proof of Lemma 6.2**, the cyclic quotient of degree `q`: if a finite abelian group `G` (the ray
class group) has a subgroup `A` (the residue part) with `q ∣ |A|` and `q ∤ [G : A]` (`q` prime), then
some homomorphism `G → ℤ/qℤ` is already surjective on `A` (so the degree-`q` extension it cuts out
is ramified at the prime). -/
theorem lemma_6_2_group {G : Type*} [CommGroup G] [Finite G] (A : Subgroup G) {q : ℕ}
    (hq : q.Prime) (hA : q ∣ Nat.card A) (hidx : ¬ q ∣ A.index) :
    ∃ φ : G →* Multiplicative (ZMod q), Function.Surjective (φ.comp A.subtype) :=
  lemma_6_2_group_proved A hq hA hidx

/-- **Proof of Theorem B**, the last step: in a finite Galois extension `Ω/ℚ`,
if `g₁⁻¹ g₂ ∈ H_K ↔ g₁⁻¹ g₂ ∈ g₀ H_L g₀⁻¹` for all `g₁, g₂` (comparison of (6.1) and (6.2)), then
`K = g₀(L)`, and so `K ≅ L`. -/
theorem thm_B_final {Ω : Type*} [Field Ω] [CharZero Ω] [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]
    (K L : IntermediateField ℚ Ω) (g₀ : Ω ≃ₐ[ℚ] Ω)
    (h : ∀ g₁ g₂ : Ω ≃ₐ[ℚ] Ω,
      g₁⁻¹ * g₂ ∈ K.fixingSubgroup ↔ g₁⁻¹ * g₂ ∈ (MulAut.conj g₀) • L.fixingSubgroup) :
    K = L.map (g₀ : Ω →ₐ[ℚ] Ω) ∧ Nonempty (K ≃+* L) :=
  thm_B_final_proved K L g₀ h

/-- **Proof of Corollary C**, the signature: if `r₂(N) = [L : ℚ]` and
`[N : ℚ] = 2 [L : ℚ]`, then `r₁(N) = 0`, so `N` is totally complex. -/
theorem cor_C_signature (N : Type*) [Field N] [NumberField N] (n : ℕ)
    (h₂ : nrComplexPlaces N = n) (hdeg : Module.finrank ℚ N = 2 * n) :
    nrRealPlaces N = 0 ∧ IsTotallyComplex N :=
  cor_C_signature_proved N n h₂ hdeg

/-- **Proof of Corollary C**, the maximal totally real subfield: if `M` is totally
complex and quadratic over a totally real subfield `K`, then every totally real subfield of `M` lies
in `K`, and `K` is the maximal real subfield of `M`. -/
theorem cor_C_max_real (M : Type*) [Field M] [NumberField M] [IsTotallyComplex M]
    (K : Subfield M) [IsTotallyReal K] [Algebra.IsQuadraticExtension K M] :
    (∀ E : Subfield M, IsTotallyReal E → E ≤ K) ∧ K = maximalRealSubfield M :=
  cor_C_max_real_proved M K

/-- **Proof of Corollary C**, the descent: if `M` and `N` are totally complex quadratic extensions of
totally real fields `K` and `L`, every isomorphism `φ : M ≅ N` restricts to an isomorphism
`ψ : K ≅ L` (`φ ∘ (K → M) = (L → N) ∘ ψ`). -/
theorem cor_C_descent (K L : Type*) [Field K] [Field L] [IsTotallyReal K] [IsTotallyReal L]
    {M N : Type*} [Field M] [Field N] [NumberField M] [NumberField N]
    [IsTotallyComplex M] [IsTotallyComplex N] [Algebra K M] [Algebra L N]
    [Algebra.IsQuadraticExtension K M] [Algebra.IsQuadraticExtension L N] (φ : M ≃+* N) :
    ∃ ψ : K ≃+* L, ∀ x, algebraMap L N (ψ x) = φ (algebraMap K M x) :=
  cor_C_descent_proved K L φ

end MetabelianNU
