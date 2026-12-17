-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Closed derived series and the images of subgroups -/

@[expose] public section
namespace MetabelianNU

/-- The closure of the algebraic derived series. By continuity of the commutator
this agrees with taking a closed commutator at each successive step. -/
def closedDerived (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    Subgroup G :=
  (derivedSeries G n).topologicalClosure

instance {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    (closedDerived G n).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- The image of a subgroup in the quotient by the n-th closed derived subgroup. -/
abbrev solvableImage {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : Subgroup G) (n : ℕ) :=
  F.map (QuotientGroup.mk' (closedDerived G n))

end MetabelianNU
