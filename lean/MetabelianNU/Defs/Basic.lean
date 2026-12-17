-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Definitions for the metabelian Neukirch–Uchida statements

The named objects that the statements use.

* `Cosets H`: the disjoint union `⨆ i, G ⧸ H i` of the coset spaces of a family of subgroups; functions
  `Cosets H → F` form the `F[G]`-module `⨁ i, Ind_{H i}^G F`.
* `translate F H x v`: the action of `x ∈ G` on that module, `(x · v)(i, a) = v(i, x⁻¹ a)`.
* `CosetEquivalent F H K`: the two modules `⨁ Ind_{H i}^G F` and `⨁ Ind_{K j}^G F` are isomorphic as
  `F[G]`-modules (an `F`-linear isomorphism commuting with every `x ∈ G`).
* `Supported P U`, `residual G P`, `proQ G q`: open subgroups whose index has all prime divisors in `P`;
  the intersection of those subgroups; and the projection of `G` onto `G ⧸ residual G (· = q)`, the
  maximal pro-`q` quotient of a compact abelian group.
* `onesCount c χ = #{i | c i χ = 1}`: for functionals `c i` on an `𝔽₂`-vector space, the number of them
  taking the value `1` at `χ` (the function `f_K` of §2.4, with `c i` evaluation at a real-place complex
  conjugation).
* `WaldschmidtSplitting X Y`: the conclusion of Waldschmidt's theorem [Wal81, Théorème 1.1.p] for two
  `ℤ`-lattices `X, Y` in `F^R` (direct sum splittings with `⟨X₁, Y₂⟩ = 0` and the two rank inequalities).
* `liftCoset H w`: the right-`H`-invariant function `g ↦ w (g H)` on `G` (the embedding `ι` of §4.2).
* `avgRight H f`: the right-`H`-average `g ↦ |H|⁻¹ ∑_{h ∈ H} f (g h)` (the map `π_H` of §4.2, valued in
  right-`H`-invariant functions on `G`).
* `heckeAct H c w`: the function `x ↦ ∑_{y ∈ G ⧸ H} c(y) w(x y)` on `G`, which is `ι(w) · γ_c` of §4.2.
-/

@[expose] public section

namespace MetabelianNU

section Cosets

variable {G I J : Type*} [CommGroup G] (F : Type*) [Field F]

/-- Coset basis of a sum of representations induced from trivial characters. -/
abbrev Cosets (H : I → Subgroup G) := Σ i, G ⧸ H i

/-- The left permutation action on functions, by inverse translation on cosets. -/
def translate (H : I → Subgroup G) (x : G) (v : Cosets H → F) : Cosets H → F :=
  fun a => v ⟨a.1, ((x⁻¹ : G) : G ⧸ H a.1) * a.2⟩

/-- A linear isomorphism intertwining all group elements in the two permutation modules. -/
def CosetEquivalent (H : I → Subgroup G) (K : J → Subgroup G) : Prop :=
  ∃ e : (Cosets H → F) ≃ₗ[F] (Cosets K → F),
    ∀ x v, e (translate F H x v) = translate F K x (e v)

end Cosets

section ProQ

/-- Open subgroups for which every prime divisor of the index satisfies `P`. -/
def Supported {G : Type*} [CommGroup G] [TopologicalSpace G] (P : ℕ → Prop)
    (U : OpenSubgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ U.toSubgroup.index → P p

/-- Intersection of the open subgroups whose index has all prime divisors in `P`. -/
def residual (G : Type*) [CommGroup G] [TopologicalSpace G] (P : ℕ → Prop) :
    Subgroup G :=
  ⨅ U : {U : OpenSubgroup G // Supported P U}, U.val.toSubgroup

/-- The projection `G → G ⧸ residual G (· = q)` onto the maximal pro-`q` quotient. -/
def proQ (G : Type*) [CommGroup G] [TopologicalSpace G] (q : ℕ) :
    G →* G ⧸ residual G (fun p => p = q) :=
  QuotientGroup.mk' _

end ProQ

section F2

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- `#{i | c i χ = 1}` for a finite family of `𝔽₂`-valued functionals `c`. -/
def onesCount {r : ℕ} (c : Fin r → Module.Dual (ZMod 2) V) (χ : V) : ℕ :=
  (Finset.univ.filter fun i => c i χ = 1).card

end F2

section Waldschmidt

variable {F : Type*} [Field F] {R : ℕ}

/-- The conclusion of [Wal81, Théorème 1.1.p] for the lattices `X, Y ⊆ F^R`: splittings
`X = X₁ ⊕ X₂`, `Y = Y₁ ⊕ Y₂` with `⟨X₁, Y₂⟩ = 0`, `k₁/R₁ > k/R` and `m₁ k₁ ≤ R₁ (m₁ + k₁)`, where
`k = rk X`, `k₁ = rk X₁`, `m₁ = rk Y₁`, `R` is the ambient dimension and `R₁ = dim (F X₁)`. -/
def WaldschmidtSplitting (X Y : Submodule ℤ (Fin R → F)) : Prop :=
  ∃ X₁ X₂ Y₁ Y₂ : Submodule ℤ (Fin R → F),
    X₁ ⊔ X₂ = X ∧ X₁ ⊓ X₂ = ⊥ ∧ Y₁ ⊔ Y₂ = Y ∧ Y₁ ⊓ Y₂ = ⊥ ∧
    (∀ x ∈ X₁, ∀ y ∈ Y₂, x ⬝ᵥ y = 0) ∧
    Module.finrank ℤ X * Module.finrank F (Submodule.span F (X₁ : Set (Fin R → F))) <
      Module.finrank ℤ X₁ * R ∧
    Module.finrank ℤ Y₁ * Module.finrank ℤ X₁ ≤
      Module.finrank F (Submodule.span F (X₁ : Set (Fin R → F))) *
        (Module.finrank ℤ Y₁ + Module.finrank ℤ X₁)

end Waldschmidt

section Hecke

variable {G : Type*} [Group G] (H : Subgroup G) {F : Type*} [Field F]

/-- The embedding `ι : F[G/H] → F[G]` as right-`H`-invariant functions. -/
def liftCoset (w : G ⧸ H → F) : G → F := fun g => w (g : G ⧸ H)

/-- The right-`H`-average `g ↦ |H|⁻¹ ∑_{h ∈ H} f (g h)`. -/
noncomputable def avgRight [Fintype H] (f : G → F) : G → F :=
  fun g => (Fintype.card H : F)⁻¹ * ∑ h : H, f (g * h)

/-- `ι(w) · γ_c` for `c ∈ ℚ[G/H]`: the function `x ↦ ∑_{y ∈ G ⧸ H} c(y) w(x y)`. -/
noncomputable def heckeAct [CharZero F] [Fintype (G ⧸ H)] (c : G ⧸ H → ℚ) (w : G ⧸ H → F) :
    G → F :=
  fun x => ∑ y : G ⧸ H, (c y : F) * w (x • y)

end Hecke

end MetabelianNU
