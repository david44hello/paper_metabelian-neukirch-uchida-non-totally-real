-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.InvariantBasisNumber

/-! # Deduction of the rank bound from the splitting theorem -/

public section
namespace MetabelianNU

/-- The two inequalities for the splitting cannot both hold if the whole
second lattice is in the first summand and the desired bound fails. -/
private theorem rank_contradiction {k m R a b : ℕ} (ha : a ≤ k)
    (h : R * (k + m) < k * m) (h₁ : k * b < a * R)
    (h₂ : m * a ≤ b * (m + a)) : False := by
  have hap : 0 < a := Nat.pos_of_ne_zero fun hz => by simp [hz] at h₁
  have : a * (k * m) < a * (k * m) := calc
    _ = k * (m * a) := by ac_rfl
    _ ≤ k * (b * (m + a)) := Nat.mul_le_mul_left k h₂
    _ = k * b * (m + a) := (Nat.mul_assoc ..).symm
    _ ≤ a * R * (k + m) :=
      Nat.mul_le_mul h₁.le (by rw [Nat.add_comm k m]; exact Nat.add_le_add_left ha m)
    _ = a * (R * (k + m)) := Nat.mul_assoc ..
    _ < a * (k * m) := Nat.mul_lt_mul_of_pos_left h hap
  exact (Nat.lt_irrefl _ this)

theorem lemma_4_1_proved {F : Type*} [Field F] {R : ℕ} (X Y : Submodule ℤ (Fin R → F))
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (hnd : ∀ x ∈ X, ∀ y ∈ Y, x ≠ 0 → y ≠ 0 → x ⬝ᵥ y ≠ 0)
    (hW : R * (Module.finrank ℤ X + Module.finrank ℤ Y) < Module.finrank ℤ X * Module.finrank ℤ Y →
        WaldschmidtSplitting X Y) :
    Module.finrank ℤ X * Module.finrank ℤ Y ≤ R * (Module.finrank ℤ X + Module.finrank ℤ Y) := by
  -- The strict rank inequalities already force the nonzero summand we need.
  clear hX hY
  by_contra! h
  obtain ⟨X₁, X₂, Y₁, Y₂, hsumX, _, hsumY, _, orth, strict, bound⟩ := hW h
  have hle : X₁ ≤ X := le_sup_left.trans_eq hsumX
  have hle' : Y₂ ≤ Y := le_sup_right.trans_eq hsumY
  have hne : X₁ ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot, zero_mul] at strict
    exact Nat.not_lt_zero _ strict
  obtain ⟨x, hx, hnx⟩ := X₁.ne_bot_iff.mp hne
  have hzero : Y₂ = ⊥ := by
    by_contra hn
    obtain ⟨y, hy, hny⟩ := Y₂.ne_bot_iff.mp hn
    exact hnd x (hle hx) y (hle' hy) hnx hny (orth x hx y hy)
  rw [hzero, sup_bot_eq] at hsumY
  rw [hsumY] at bound
  exact rank_contradiction (Submodule.finrank_mono hle) h strict bound

end MetabelianNU
