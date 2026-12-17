# The Metabelian Galois Group Determines Every Non-Totally-Real Number Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Metabelian Galois Group Determines Every Non-Totally-Real Number Field*.

## Summary

Let `K` and `L` be algebraic number fields, and let `G_K^m` and `G_L^m` denote the maximal `m`-step solvable quotients of their absolute Galois groups. Answering Question 1 of Saïdi and Tamagawa (*J. Reine Angew. Math.* 789, 2022) for all non-totally-real number fields, we prove unconditionally that if `K` is not totally real (or more generally if the maximal pro-`ℓ` abelian torsion-free quotient `Γ_ℓ(K)` of `G_K^1` has `ℤ_ℓ`-rank at least `2` for some odd prime `ℓ`), then any isomorphism of profinite groups `G_K^2 ≅ G_L^2` implies a field isomorphism `K ≅ L`. For arbitrary number fields `K` (including totally real fields), we also show unconditionally, without assuming Leopoldt's conjecture, that `G_K^2` determines the signature `(r₁(K), r₂(K))`, the degree `[K : ℚ]`, and the archimedean decomposition groups modulo squares in `G_K^1 / (G_K^1)^2`. Combining these two theorems via CM quadratic extensions yields a direct proof of the full 3-step solvable Neukirch–Uchida theorem (`G_K^3 ≅ G_L^3 ⇒ K ≅ L`) for all number fields.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/metabelian_neukirch_uchida_non_totally_real_v1.pdf` | Frozen `v1` manuscript PDF (17 pages) |
| `paper/metabelian_neukirch_uchida_non_totally_real.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`MetabelianNU`, `27` mapped declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`27` mapped declarations: `23` proved directly and `4` proved given explicit arithmetic hypotheses, `0` custom axioms; number-field arithmetic remains in paper):** We formalize in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, selected group-theoretic, linear-algebraic, and combinatorial steps of the proofs: Lemma 2.1 and the identity `(Ũ₃)² = G_M²` for compact Hausdorff groups with the closed derived series, the weight step of Lemma 2.2, the `𝔽₂`-linear algebra by which `f_K` determines `r₁(K)` and the real-place evaluation functionals in Theorem A, Lemmas 4.2, 4.3(2), and 5.1, the numerical bounds of Theorem 4.4 from the rank inequalities, the finite-group steps of Lemma 6.2, the final step of Theorem B, and the CM descent in Corollary C; plus Lemma 4.1 from the conclusion of Waldschmidt's theorem for the paper's lattices and Proposition 5.2 in group-theoretic form from the isomorphisms (3.4) and the bounds of Theorem 4.4(1). Class field theory, Iwasawa theory, the Chebotarev density theorem, Waldschmidt's theorem, and Bauer's theorem remain outside the formalization, so Theorems A and B and Corollary C themselves are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
