# Actual Hom descent replay and integration proposal — 2026-12-24

Parent b9478059d43d57753c693cfdf2fd1eb22b3e7e6e. Run 51556621685, jobs 159341298269 and 159341298650: both succeeded. Exact ordered audit names in both logs:
- PaperIII.RevisedElementaryDescent.actual_hom_quotient_eigenintertwiner
- PaperIII.RevisedElementaryDescent.actual_hom_quotient_twist_equiv
Both have only propext, Classical.choice, Quot.sound. Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 confirmed. Existing aggregate has 1530 unique names; all 1446 baseline names remain. Proposed 1532 unique aggregate, not verified until two combined replays. Run 51556621601 still active at inspection, so do not advance ref or dispatch duplicate jobs.

New separate uncompiled candidate RevisedCommonConstituentHom proves the actual composite of an equivariant surjection and an equivariant injection is a nonzero restricted Hom invariant. Do not import it into the aggregate until independent replay. Remaining Lemma 2.10: Clifford restriction semisimplicity, actual common constituent maps from Jordan–Hölder and dimension from common semisimplification. The proof can use the socle of the restricted irreducible target: every translate of a simple H-submodule by G is simple because H is normal; their sum is G-stable and nonzero. Then any simple quotient of W|H is a submodule of V|H if their semisimplifications agree. No extra hypotheses may survive in the final certificate.

Lemma 6.2: existing AdjacentLatticeQuotients at d348a13f717a236662a1a997170059ba7687eb10 supplies intermediate_exact, uniformizerQuotientEquiv, finiteAdjacentChain and compositionSeries_factor_product_equiv. To apply to noncomparable lattices, use a common stable superlattice L1+L2 (or homothety) and derive the power bound by finite generation and equality of generic fibres; then concatenate comparisons. Composition-factor additivity and actual residue-module transport still outstanding.

Private source raw materialization failed and source hash not independently checked. Active register reread: 7/64, 5/34 carried forward, no new manuscript certificate. No private source included.
