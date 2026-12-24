# December 24 — actual Hom descent replay repair

At head 88a2e885e08e6d15d629182b5b68ba7b29cf55a3, both focused replays in run 51518950725 (jobs 159217900480 and 159217900785) failed to elaborate the same two expressions, with the pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The failed declaration is PaperIII.RevisedElementaryDescent.actual_hom_quotient_eigenintertwiner.

- Line 18: explicit Representation.invariants replaces invalid MonoidHom.invariants field notation on the restriction.
- Line 41: supply both explicit representation arguments to Representation.IntertwiningMap.isIntertwining, using the actual quotient lift. See https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Intertwining.html and Invariants.html. The public docs are not a pinned compilation check.
- The same audit name and mathematical hypotheses/conclusion are retained. No new axioms or admissions. This is a candidate repair, not a successful build.

Run 51518950550 reported success; run 51518950534 was still active at inspection. Do not duplicate active aggregate jobs. The previous 1530 regular declaration aggregate remains the last reported strict double replay. Five external audits remain separate. No fresh manuscript certificates.

Independent Lemma 6.2 review: PaperIII/AdjacentLatticeQuotients.lean at d348a13f717a236662a1a997170059ba7687eb10 already constructs actual S-linear quotient exact sequences, scalar multiplication quotient equivalence, finite adjacent chains and Jordan–Hölder product comparison. Run 51382812926 reported success. For adjacent L' between pi L and L, work in L/pi L': compare composition-series refinements through pi L/pi L' and L'/pi L'. The common factors L'/pi L and L/L' (the latter equivariantly isomorphic to pi L/pi L') yield the same factor multiset for L/pi L and L'/pi L'. Composition-series existence, transport and cancellation, plus connecting arbitrary actual stable lattices by commensurability, remain to be formalized; this is not a new audit target.

The December 20 private source could not be materialized or hash-checked. Register confirms 7/64, 5/34 carried forward; Lemma 2.10 (743–754, lem:residual-quadratic-descent and lem:quadratic-descent) still needs actual nonzero restricted Hom from the revised hypotheses and promotion to an isomorphism; Lemma 6.2 (1918–1926, lem:integralcomparison) remains partial. No manuscript text or archive is included, no register changes.
