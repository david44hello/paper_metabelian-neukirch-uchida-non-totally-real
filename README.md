# The Metabelian Galois Group Determines Every Non-Totally-Real Number Field

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/XBJAS.RGOFW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25572652  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25324829  
**Hexagon:** https://hexagonmath.org/2612.04564  

## Summary

Let K and L be algebraic number fields, and let G_K^m and G_L^m denote the maximal m-step solvable quotients of their absolute Galois groups. Answering Question 1 of Saïdi and Tamagawa (J. Reine Angew. Math. 789, 2022) for all non-totally-real number fields, we prove unconditionally that if K is not totally real (or more generally if the maximal pro-ℓ abelian torsion-free quotient Γ_ℓ(K) of G_K^1 has ℤ_ℓ-rank at least 2 for some odd prime ℓ), then any isomorphism of profinite groups G_K^2 ≅ G_L^2 implies a field isomorphism K ≅ L. This sharpens Saïdi and Tamagawa's 3-step solvable Neukirch–Uchida theorem to depth m = 2 for all non-totally-real number fields, drawing a sharp boundary with the counterexamples of Onabe, Angelakis–Stevenhagen (G_K^1), and Koymans–Pagano (2-step nilpotent quotients) for imaginary quadratic fields. For arbitrary number fields K (including totally real fields), we also show unconditionally, without assuming Leopoldt's conjecture, that G_K^2 determines the signature (r_1(K), r_2(K)), the degree [K:ℚ], and the archimedean decomposition groups modulo squares in G_K^1/(G_K^1)^2. Combining these two theorems via CM quadratic extensions yields a direct proof of the full 3-step solvable Neukirch–Uchida theorem (G_K^3 ≅ G_L^3 implies K ≅ L) for all number fields that avoids the Dirichlet L-series characterization of Cornelissen, de Smit, Li, Marcolli, and Smit (as does the alternative proof of Saïdi and Tamagawa). The proof analyzes height-1 cyclotomic annihilator modules in multivariable Iwasawa theory, bounds the prime fibers of Frobenius lines uniformly by combining self-adjoint Hecke idempotents with the ℓ-adic Waldschmidt–Masser rank theorem for matrices of ℓ-adic logarithms, recovers pro-q decomposition and inertia groups by a subgroup-covering and compactness argument, and concludes with Bauer's theorem and cyclic q-extensions ramified at a single prime.

## Repository Contents

- `paper/metabelian_neukirch_uchida_non_totally_real_v2.pdf` — Frozen `v2` manuscript PDF (17 pages).
- `paper/metabelian_neukirch_uchida_non_totally_real_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 23 of 27 checked statements are proved unconditionally (Lemma 2.1 and the closed-derived-series recursion and quotient identity of Section 1 and Corollary C in abstract and compact Hausdorff forms, the weight-separation step of Lemma 2.2, the mod-2 linear-algebra and degree steps of Theorem A, the unit-logarithm identity of Lemma 4.2, the arithmetic bounds of Lemma 4.1 and Theorem 4.4, Lemma 4.3(2) as an abstract submodule implication, Lemma 5.1 and its finite-group covering step, the compactness step of Proposition 5.2, the finite-group steps of Lemma 6.2, the final Galois-theory step of Theorem B, and the signature, maximal-real-subfield, and CM-descent steps of Corollary C), and 4 (the lattice and matrix rank-bound forms of Lemma 4.1, the abstract subspace-averaging step of Lemma 4.2, and Proposition 5.2 in group-theoretic form) are proved from the conclusion of Waldschmidt's theorem (Waldschmidt, 1981) for the paper's lattices for Lemma 4.1, its stated subspace-averaging hypotheses for Lemma 4.2, and the quotient coset-equivalence isomorphisms of display 3.4 and fiber bound of Theorem 4.4(1) for Proposition 5.2, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Corollary C, Lemmas 2.2–2.6, 3.1, 4.3(1), and 6.2, Propositions 2.5, 2.7, and 6.1, Theorems 3.2 and 4.4, Corollary 5.3, and the underlying class field theory, Iwasawa theory, Chebotarev density theorem, Waldschmidt's theorem, and Bauer's theorem are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:31:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
