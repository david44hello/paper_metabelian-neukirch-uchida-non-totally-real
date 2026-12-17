-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MetabelianNU.Defs.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Logarithmic spans of the units in a field and a fixed subfield -/

@[expose] public section
namespace MetabelianNU

variable {Ω F : Type*} [Field Ω] [CharZero Ω] [Field F]

/-- A unit of the ring of integers, written in the ambient field. -/
def IntegralUnit (u : Ω) : Prop := u ≠ 0 ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹

/-- The span of the conjugate logarithms of all units of the ring of integers. -/
def ambientLogs (L : Ω → F) : Submodule F (Gal(Ω/ℚ) → F) :=
  Submodule.span F {f | ∃ u : Ω, IntegralUnit u ∧ ∀ g : Gal(Ω/ℚ), f g = L (g u)}

/-- The analogous span for units of the fixed field, indexed by the cosets. -/
def fixedLogs (H : Subgroup Gal(Ω/ℚ)) (L : Ω → F) : Submodule F (Gal(Ω/ℚ) ⧸ H → F) :=
  Submodule.span F {w | ∃ u : Ω, IntegralUnit u ∧ u ∈ IntermediateField.fixedField H ∧
    ∀ g : Gal(Ω/ℚ), w (g : Gal(Ω/ℚ) ⧸ H) = L (g u)}

end MetabelianNU
