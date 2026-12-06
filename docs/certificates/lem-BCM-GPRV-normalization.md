# Certification: lem:BCM-GPRV-normalization

Register ID 42. Original LaTeX, 1 November 2026, lines 2223–2262; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Exact statement and proof read directly. No unpublished source republished.

Proof commit a857b8552eb6fc37087dc3265d4a2f26d8e093f3; run 47618482857, integrated build and independent replay both successful (8964 jobs each, 181 distinct audited declarations). Main declaration `PaperIII.Manuscript42.bcm_gprv_normalization`. Transitive audit restricted to propext, Classical.choice, Quot.sound in both jobs. Lean/Mathlib v4.34.0 pinned manifest unchanged.

## Correspondence audit

Source q is the cardinality of F, n=q-1, and the integer h is n/3. Since 3 divides n in the source, integer division gives exactly the source exponent; the other upper exponent is 2h, both lower exponents n. The generator condition is orderOf omega = n. The same actual MulChar and AddChar are used in both expressions. gauss_zero_extended establishes the equality of indexedGauss with the source sum over nonzero elements, including the trivial multiplicative character. The source product over i=1,2 is represented by Fin 2, and bcmTerm expands that product as two fractions. Both independently written summands are proved equal for every integer j, and the sums range from 0 to n-1 with the common factor 1/(1-q). The literal t is retained. The proof works over any coefficient field with the supplied character, so the source characteristic-zero, q congruence and nontrivial additive character assumptions specialize the result; no stronger assumption is imposed. The cited BCM point-count application is not a conclusion of this lemma and is not certified here. This certificate compares the formulas as displayed in the manuscript, not all alternate normalizations or an independent formalization of the cited papers.

Certification is limited to the original lemma's mathematical implication under the explicit representation of its stated hypotheses. No surrounding theorem or literature input is certified by this entry.
