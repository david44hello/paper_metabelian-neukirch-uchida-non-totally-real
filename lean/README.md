# Lean proofs: steps of the metabelian Neukirch–Uchida theorem

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real).

This folder proves in Lean 4, with Lean's mathematical library, selected group-theoretic, linear-algebraic and combinatorial steps of the paper's proofs: Lemma 2.1 and the identity `(Ũ₃)² = G_M²` of Corollary C for compact Hausdorff groups with the closed derived series, the weight step of Lemma 2.2, the `𝔽₂`-linear algebra by which `f_K` determines `r₁` and the real-place evaluation functionals in Theorem A, Lemmas 4.2 and 4.3(2), the numerical bounds of Theorem 4.4 from the rank inequalities, Lemma 5.1, the finite-group steps of Lemma 6.2, the last step of the proof of Theorem B, and the descent in the proof of Corollary C. These are proved from Lean's standard axioms, with their hypotheses stated in full. Lemma 4.1 is proved given the conclusion of Waldschmidt's theorem for the paper's lattices, and Proposition 5.2 in group-theoretic form given the isomorphisms (3.4) and the bounds of Theorem 4.4(1). Theorems A and B and Corollary C, which also rest on class field theory, Iwasawa theory, the Chebotarev density theorem and Bauer's theorem, are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 26 mapped rows (16 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
