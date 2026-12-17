-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Order.PiLex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Arithmetic steps: Lemma 2.2(1) weight separation, Lemma 4.1 "in particular", Theorem 4.4 counts

* `lemma_2_2_weight_separation_proved`: a colex-minimal `e* ∈ S` (well-foundedness of the colex
  order on `Fin d → ℕ`), weights `k j = j · (∑ e* + 1)`, and the unique-minimum inequality.
* `lemma_4_1_particular_proved`, `thm_4_4_1_bound_proved`, `thm_4_4_2_bound_proved`: natural-number
  arithmetic.
-/

@[expose] public section
namespace MetabelianNU
noncomputable section

/-! ## §2.2: the weight-separation step of Lemma 2.2(1) -/

/-- A nonempty `S ⊆ ℕ^d` has a colex-minimal element: at the largest index where `e ≠ e*`
differ, `e*` is smaller. -/
theorem arith_exists_colex_min {d : ℕ} (S : Set (Fin d → ℕ)) (hS : S.Nonempty) :
    ∃ estar ∈ S, ∀ e ∈ S, e ≠ estar → ∃ j, estar j < e j ∧ ∀ m, j < m → e m = estar m := by
  obtain ⟨c, ⟨estar, hmem, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Colex (Fin d → ℕ))).has_min (toColex '' S) (hS.image _)
  refine ⟨estar, hmem, fun e he hne => ?_⟩
  have hle : toColex estar ≤ toColex e := not_lt.mp (hmin _ ⟨e, he, rfl⟩)
  have hlt : toColex estar < toColex e :=
    lt_of_le_of_ne hle (fun h => hne (toColex.injective h).symm)
  obtain ⟨j, hj, hjlt⟩ := hlt
  exact ⟨j, hjlt, fun m hm => (hj m hm).symm⟩

/-- The weights `k j = j · N` with `N = ∑ e* + 1` separate `e*`. -/
theorem arith_exists_weights {d : ℕ} (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (estar : Fin d → ℕ) :
    ∃ k : Fin d → ℕ, (∀ h : 0 < d, k ⟨0, h⟩ = 0) ∧ StrictMono k ∧
      ∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j := by
  set T := ∑ m, estar m with hT
  set N := T + 1 with hN
  have hNpow : N < ℓ ^ N := Nat.lt_pow_self (by omega)
  have hTN : T < ℓ ^ N := by omega
  refine ⟨fun j => j.val * N, fun h => by simp, ?_, fun j => ?_⟩
  · intro a b hab
    have hab' : a.val < b.val := hab
    show a.val * N < b.val * N
    nlinarith
  · show ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ (m.val * N) * estar m < ℓ ^ (j.val * N)
    have key : ℓ ^ N * ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ (m.val * N) * estar m ≤
        ℓ ^ (j.val * N) * T := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ N * (ℓ ^ (m.val * N) * estar m)
          ≤ ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ (j.val * N) * estar m := by
            apply Finset.sum_le_sum
            intro m hm
            have hmj : m.val + 1 ≤ j.val := (Finset.mem_filter.mp hm).2
            rw [← mul_assoc, ← pow_add]
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right (by omega)
            nlinarith
        _ ≤ ∑ m, ℓ ^ (j.val * N) * estar m :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ℓ ^ (j.val * N) * T := by rw [Finset.mul_sum]
    have h2 : ℓ ^ (j.val * N) * T < ℓ ^ (j.val * N) * ℓ ^ N :=
      Nat.mul_lt_mul_of_pos_left hTN (by positivity)
    have h3 := lt_of_le_of_lt key h2
    rw [mul_comm (ℓ ^ (j.val * N))] at h3
    exact Nat.lt_of_mul_lt_mul_left h3

/-- Unique minimum: if `e* j < e j` at an index `j` above which `e = e*`, and the weights satisfy
`∑_{m < j} ℓ^{k m} e*_m < ℓ^{k j}`, then the weighted sum of `e*` is strictly smaller. -/
theorem arith_weighted_sum_lt {d : ℕ} (ℓ : ℕ) (estar e k : Fin d → ℕ)
    (hk : ∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j)
    (j : Fin d) (hj : estar j < e j) (habove : ∀ m, j < m → e m = estar m) :
    ∑ m, ℓ ^ k m * estar m < ∑ m, ℓ ^ k m * e m := by
  have hterm : ∀ m, ℓ ^ k m * estar m + (if m = j then ℓ ^ k j else 0) ≤
      ℓ ^ k m * e m + (if m < j then ℓ ^ k m * estar m else 0) := by
    intro m
    rcases lt_trichotomy m j with hmj | rfl | hjm
    · simp only [hmj.ne, hmj, ite_true, ite_false]
      omega
    · have h1 : ℓ ^ k m * (estar m + 1) ≤ ℓ ^ k m * e m := Nat.mul_le_mul_left _ hj
      simp only [lt_irrefl, ite_true, ite_false]
      rw [mul_add, mul_one] at h1
      omega
    · simp only [hjm.ne', not_lt.mpr hjm.le, habove m hjm, ite_false]
      omega
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hterm m)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter] at hsum
  simp only [Finset.mem_univ, ite_true] at hsum
  have := hk j
  omega

theorem lemma_2_2_weight_separation_proved {d : ℕ} (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (S : Set (Fin d → ℕ))
    (hS : S.Nonempty) :
    ∃ estar ∈ S,
      (∀ e ∈ S, e ≠ estar → ∃ j, estar j < e j ∧ ∀ m, j < m → e m = estar m) ∧
      (∃ k : Fin d → ℕ, (∀ h : 0 < d, k ⟨0, h⟩ = 0) ∧ StrictMono k ∧
        ∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j) ∧
      ∀ k : Fin d → ℕ, (∀ j, ∑ m ∈ Finset.univ.filter (· < j), ℓ ^ k m * estar m < ℓ ^ k j) →
        ∀ e ∈ S, e ≠ estar → ∑ m, ℓ ^ k m * estar m < ∑ m, ℓ ^ k m * e m := by
  obtain ⟨estar, hmem, hmin⟩ := arith_exists_colex_min S hS
  refine ⟨estar, hmem, hmin, arith_exists_weights ℓ hℓ estar, fun k hk e he hne => ?_⟩
  obtain ⟨j, hj, habove⟩ := hmin e he hne
  exact arith_weighted_sum_lt ℓ estar e k hk j hj habove

/-! ## §4: the counts of Lemma 4.1 and Theorem 4.4 -/

theorem lemma_4_1_particular_proved (k m R t : ℕ) (h : k * m ≤ R * (k + m)) (hR : R + t ≤ m)
    (ht : 1 ≤ t) : t * k ≤ m * (m - t) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = t + s := ⟨m - t, by omega⟩
  have hRs : R ≤ s := by omega
  rw [Nat.add_sub_cancel_left]
  have h2 : R * (k + (t + s)) ≤ s * (k + (t + s)) := Nat.mul_le_mul_right _ hRs
  nlinarith

theorem thm_4_4_2_bound_proved (n k R : ℕ) (hR : R + 1 ≤ n) (h : k * n ≤ R * (k + n)) :
    k ≤ n * (n - 1) := by
  simpa using lemma_4_1_particular_proved k n R 1 h hR le_rfl

theorem thm_4_4_1_bound_proved (n m r k R : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hR : R + (r - 1) ≤ m) (h : k * m ≤ R * (k + m)) :
    k ≤ m * (m - 1) ∧ m * (m - 1) ≤ n * (n - 1) :=
  ⟨thm_4_4_2_bound_proved m k R (by omega) h, Nat.mul_le_mul hmn (Nat.sub_le_sub_right hmn 1)⟩

end
end MetabelianNU
