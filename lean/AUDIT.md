# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 16.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MetabelianNU.closedDerived_succ` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.cor_C_descent` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.cor_C_max_real` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.cor_C_quotient` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.cor_C_signature` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_2_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_2_1_topological` | 13, 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_2_2_weight_separation` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_1` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_1_matrix` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_1_particular` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_2` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_2_units` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_4_3_2` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_5_1` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_5_1_covering` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_6_2_cyclic` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.lemma_6_2_group` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.prop_5_2` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.prop_5_2_compactness` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_4_4_1_bound` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_4_4_2_bound` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_A_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_A_degree` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_A_hyperplane` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_A_r1_max` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MetabelianNU.thm_B_final` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
