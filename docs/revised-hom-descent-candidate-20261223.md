# December 23 — external replay review and actual Hom descent candidate

Parent: 9f9c88989b3370f92b514e418930ccd3e85acbed. Active source remains the author's private December 20 revision. Raw-byte materialization failed; no fresh manuscript-level certification or source-hash confirmation. Revised register stays 7/64, 5/34 lemmas.

External run 51384740137, jobs 158763440239 and 158763441114, completed successfully. Exact audit sources and both job logs reviewed; pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Four revised declarations and one repaired path declaration have successful independent replays:
- PaperIII.ExternalRevisedPromotion.promote_finite_twist_separate_bad_sets
- PaperIII.ExternalRevisedLevelFive.level_five_cofinite_residue_model
- PaperIII.ExternalRevisedCyclotomicEdge.cyclotomicRestriction
- PaperIII.ExternalRevisedCyclotomicEdge.actual_cyclotomic_edge_from_cofinite_euler
- PaperIII.ExternalActualPrimePath.all_vertices_actual_prime_places

These are external-track results, not additional regular aggregate targets. The actual attached eigenform system, motivic trace-field containment and Euler/Frobenius identification are still inputs. The path result supports conditional Theorem 7.2, not unconditional Corollary 4.7.

The regular aggregate run 51501313085 is still in progress (build success, independent replay in progress at inspection). Do not duplicate it or advance the current repair branch while active. All 1530 audit names and imports are untouched.

Candidate: RevisedActualHomDescent.lean uses the actual invariant subspace of sigma.linHom rho and Mathlib's quotientToInvariants and quotientToInvariants_lift, located in the pinned Invariants.lean source. The quotient's commutativity follows from exponent two. The previously verified common sign character produces a nonzero twisted intertwiner. Audit_UpdatedActualHomDescent is not an aggregate import (actual filename Audit_RevisedActualHomDescent.lean). Candidate is uncompiled; run a clean independent pair before any integration. Remaining gates: derive nonzero Hom from common semisimplifications using normal-subgroup restriction semisimplicity for finite-dimensional semisimple representations; use irreducibility of rho and equality of dimensions to show the twisted intertwiner is invertible. Do not require irreducible restriction.

Mathematical proof of the restriction step: choose a nonzero simple H-submodule of a finite-dimensional simple G-module. The sum of its G-translates is G-invariant and nonzero, hence the entire module. Normality makes each translate simple as an H-module, so the restriction is semisimple. Apply this to each simple G-summand. Common restriction semisimplification thus supplies a nonzero H-intertwiner. A nonzero eigenintertwiner on Hom_H(W,V) has G-stable image, so is surjective when V is irreducible; equal finite dimensions imply invertibility. This is a mathematical route, not a completed Lean proof.

Lemma 7.11: actual Čech quotient checked separately; derived H^1 identification still requires Mayer–Vietoris and affine vanishing. Lemma 6.2: actual arbitrary-rank stable lattice bases and semisimplification remain outstanding.


## Subsequent integration gate
Run 51501313085 completed successfully. Independent replay job 159187532192 has exactly 1530 named audits in the same order as PaperIII/Audit.lean; no unapproved transitive axioms. Direct comparison against aa3907286fdb8d6c54b5a9ff370fb8c09b0b17a7 retains all 1446 baseline names. A focused two-replay workflow is staged for RevisedActualHomDescent only, using the existing pinned clean replay and strict name/axiom checks. No new candidate is an aggregate import or manuscript certificate.
