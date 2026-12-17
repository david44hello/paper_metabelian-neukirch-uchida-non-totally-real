# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the group-theoretic, linear-algebraic and combinatorial steps of the paper's proofs. The paper's Theorems A and B and Corollary C concern the maximal `m`-step solvable quotients of absolute Galois groups of number fields; their proofs also rest on class field theory, the Galois cohomology and multivariable Iwasawa theory of number fields [NSW08], the Chebotarev density theorem, the `ℓ`-adic transcendence theorem of Waldschmidt [Wal81] and Bauer's theorem [Bau16]. Those parts are not formalized here, so Theorems A and B and Corollary C themselves are not formalized.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [MetabelianNU/Defs/](MetabelianNU/Defs/) and the statements in [MetabelianNU/Paper/Statements.lean](MetabelianNU/Paper/Statements.lean). Each summary below inherits every hypothesis of its Lean theorem; the statements are the exact claims.

## Proved

Each theorem in this section is proved from Lean's three standard axioms, with its hypotheses stated in full.

§2 and Corollary C: derived series.

- `closedDerived_succ`: the closed derived series `closedDerived G n`, the closure of the `n`-th algebraic derived subgroup, satisfies the paper's recursion `G^{[n+1]} = closure [G^{[n]}, G^{[n]}]`.
- `lemma_2_1_topological` (Lemma 2.1 for `n = 1`; the identity `(Ũ₃)² = G_M²` of Corollary C for `n = 2`): for a compact Hausdorff group `G` and a closed subgroup `F` containing `G^{[1]}`, `G^{[n+1]} ⊆ F^{[n]}`, and the projection `G → G/G^{[n+1]}` induces an isomorphism of topological groups from `F/F^{[n]}` onto the maximal `n`-step solvable quotient of the image of `F`.
- `lemma_2_1`, `cor_C_quotient`: the same two statements for abstract groups with the algebraic derived series. If a subgroup `F` of `G` contains the commutator subgroup `G^{[1]}`, then `G^{[2]} ⊆ [F, F]`, and the projection `G → G/G^{[2]}` induces an isomorphism from `F^ab` onto the abelianization of the image of `F`.

§2.2.

- `lemma_2_2_weight_separation` (the weight step of Lemma 2.2(1)): a nonempty set `S ⊆ ℕ^d` has an element `e*` that is minimal when coordinates are compared from the last one down; weights `ℓ^{k_j}` with `k₁ = 0 < k₂ < ⋯` and `ℓ^{k_j} > ∑_{m<j} ℓ^{k_m} e*_m` exist; and for every such choice the weighted sum is attained on `S` uniquely at `e*`.

Theorem A: the `𝔽₂`-linear algebra of the real places.

- `thm_A_r1_max`: for linearly independent functionals `c₁, …, c_r` on an `𝔽₂`-vector space, `f(χ) = #{i | c_i(χ) = 1}` is at most `r` and attains `r`.
- `thm_A_hyperplane`: if `f(χ₀) = 1`, exactly one `c_i` is `1` at `χ₀`, and its kernel is `{χ | f(χ + χ₀) = f(χ) + 1}`.
- `thm_A_2`: for two linearly independent families of functionals, a linear isomorphism carrying `f` for one family to `f` for the other matches the two families bijectively (`c'_{σ(i)} ∘ τ = c_i`); in particular they have the same size.
- `thm_A_degree`: number fields with the same numbers of real and of complex places have the same degree.

§4.

- `lemma_4_1_particular`, `thm_4_4_1_bound`, `thm_4_4_2_bound`: the counts that follow from the rank bound `R(k + m) ≥ km` of Lemma 4.1: `R ≤ m − t` with `t ≥ 1` gives `t k ≤ m(m − t)`; `2 ≤ r ≤ m ≤ n` with `R ≤ m − (r − 1)` gives `k ≤ m(m − 1) ≤ n(n − 1)`; and `m = n` with `R ≤ n − 1` gives `k ≤ n(n − 1)`.
- `lemma_4_2_units` (Lemma 4.2): for a field `Ω` of characteristic 0 with finite automorphism group `G = Gal(Ω/ℚ)`, a subgroup `H`, and any map `L` from `Ω` to a field of characteristic 0 with `L(ab) = L(a) + L(b)` for nonzero `a, b` (such as an `ℓ`-adic logarithm after an embedding): with `Ṽ` the span of the vectors `(L(g u))_{g ∈ G}` over the units `u` of the integers of `Ω`, and `V` the span of `(L(g u))_{gH ∈ G/H}` over the units fixed by `H`, `ι(w) ∈ Ṽ` exactly when `w ∈ V`; that is, `ι(F[G/H]) ∩ Ṽ = ι(V)`.
- `lemma_4_3_2` (Lemma 4.3(2), linear-algebra form): for a finite group `G`, a subgroup `H`, a `G`-stable subspace `K ⊆ ℚ[G/H]` and subspaces `V ⊆ F[G/H]`, `Ṽ ⊆ F[G]` over a field `F` of characteristic 0: if `ι(w) ∈ Ṽ` implies `w ∈ V`, and every `ι(w) · γ_c` with `c ∈ K` lies in `Ṽ`, then `K ⊗ F ⊆ V`.

§5.

- `lemma_5_1` (Lemma 5.1): for a finite abelian group all of whose prime divisors exceed `C`, a field of characteristic 0, and two families of at most `C` subgroups (of possibly different sizes), an isomorphism `⨁ Ind_{H_i} F ≅ ⨁ Ind_{K_j} F` of `F[G]`-modules forces a bijection of the indices matching the subgroups.
- `lemma_5_1_covering`: in a finite group all of whose prime divisors exceed `C`, two families of `k ≤ C` subgroups with equal indicator sums agree up to a permutation.
- `prop_5_2_compactness`: a downward-directed family of nonempty subsets of a finite set, monotone in the index, has nonempty intersection.

§6 and Corollary C.

- `lemma_6_2_cyclic`, `lemma_6_2_group` (the finite-group steps of Lemma 6.2): in a finite cyclic group of order divisible by a prime `q`, a subgroup of `q`-th powers has index divisible by `q`; a finite abelian group with a subgroup of order divisible by `q` and index prime to `q` has a homomorphism onto `ℤ/qℤ` that is already onto on the subgroup.
- `thm_B_final` (the last step of Theorem B): in a finite Galois extension `Ω/ℚ`, if `g₁⁻¹g₂ ∈ Gal(Ω/K) ⇔ g₁⁻¹g₂ ∈ g₀ Gal(Ω/L) g₀⁻¹` for all `g₁, g₂`, then `K = g₀(L)`.
- `cor_C_signature`: `r₂(N) = n` and `[N : ℚ] = 2n` give `r₁(N) = 0`.
- `cor_C_max_real`: a totally complex number field quadratic over a totally real subfield `K` has `K` as its maximal real subfield, containing every totally real subfield.
- `cor_C_descent`: every isomorphism of totally complex quadratic extensions of totally real fields restricts to an isomorphism of the base fields.

## Proved given stated inputs

These theorems are proved from Lean's three standard axioms; each takes the inputs named below as explicit hypotheses.

- `lemma_4_1_matrix` (Lemma 4.1): a `k × m` matrix `M` (`k, m ≥ 1`) over a field of characteristic 0, of rank `R`, with a factorization `A Bᵀ = a M` (`a ≠ 0`) through `F^R` and `dᵀ M c ≠ 0` for all nonzero rational `d, c` (condition (4.1)), has `rank M ≥ km/(k + m)`. It takes as hypothesis the conclusion of Waldschmidt's theorem [Wal81, Théorème 1.1.p, p. 118] for the lattices spanned by the rows of `A` and `B` (`hW`): if `km > R(k + m)`, there are splittings `X = X₁ ⊕ X₂`, `Y = Y₁ ⊕ Y₂` with `⟨X₁, Y₂⟩ = 0`, `k₁/R₁ > k/R` and `m₁k₁ ≤ R₁(m₁ + k₁)`. That the paper's matrix of `ℓ`-adic logarithms meets the other hypotheses of Waldschmidt's theorem is not formalized.
- `lemma_4_1` (the lattice argument of Lemma 4.1): the same bound for nonzero finitely generated `ℤ`-lattices `X, Y ⊆ F^R` with no nonzero `x ∈ X`, `y ∈ Y` orthogonal, given the conclusion of [Wal81, Théorème 1.1.p] for `X, Y`.
- `lemma_4_2` (the averaging argument of Lemma 4.2, linear-algebra form): `π_H ∘ ι = id`, and `ι(w) ∈ Ṽ` exactly when `w ∈ V`, with the two inclusions `ι(V) ⊆ Ṽ` and `π_H(Ṽ) ⊆ ι(V)` as hypotheses. Both inclusions are proved for the logarithmic spans of units in `lemma_4_2_units`.
- `prop_5_2` (Proposition 5.2, group-theoretic form): on a compact abelian group, with two families of at most `C` closed subgroups and a field of characteristic 0, if the permutation modules are isomorphic at every finite continuous quotient (by an open subgroup) whose order has all prime divisors `> C`, then the families have the same size and one bijection matches their images in the maximal pro-`q` quotient for every prime `q > C` (display (5.1)). The isomorphisms at the finite quotients (display (3.4), from Theorem 3.2) and the size bounds (Theorem 4.4(1)) are hypotheses; they rest on the paper's arithmetic, which is not formalized here.

## Not formalized

Theorems A and B and Corollary C as stated; Lemmas 2.2 (beyond its weight step), 2.3, 2.4 and 2.6; Propositions 2.5 and 2.7; Lemma 3.1; Theorem 3.2; Lemma 4.3(1); Theorem 4.4 (beyond its counts); Corollary 5.3; Proposition 6.1; Lemma 6.2 (beyond its finite-group steps). Each is named in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) with what it rests on.

## Where Lean takes another route

- The closed derived series is defined as the closure of the algebraic derived series; `closedDerived_succ` shows that it satisfies the paper's recursion. The topological statements hold for all compact Hausdorff groups, of which profinite groups are a case.
- Lemma 5.1 is proved by comparing traces of the group elements on the two permutation modules (weighted indicator sums of the subgroups) instead of comparing the multiplicities of the characters of the group; the covering argument of the paper is proved separately (`lemma_5_1_covering`).
- Theorem A's steps are stated for abstract `𝔽₂`-functionals; their identification with the real-place conjugations is not formalized.

## How the release was checked

The release commit was checked by:

1. the command of [README.md](README.md), from an empty build folder: it builds every proof, checks the hashes of the frozen statement files, scans the sources and compares Lean's `#print axioms` report for every theorem with [AUDIT.md](AUDIT.md);
2. `lake comparator` on [../comparator](../comparator), in standard and `--paranoid` mode, with NanoDa 0.4.32 as its external kernel (the setting is in [../comparator/README.md](../comparator/README.md));
3. an independent re-check of the kernel export of every safe library declaration by lean4lean, con-leche, con-ron, NanoDa 0.4.32 and leanchecker-paranoid.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
