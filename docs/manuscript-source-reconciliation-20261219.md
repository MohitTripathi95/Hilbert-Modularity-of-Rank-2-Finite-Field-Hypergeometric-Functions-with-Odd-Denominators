# Manuscript correspondence checkpoint, December 19, 2026

The archived November 1 source was recovered privately. Its SHA-256 is
`ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee`.
The original source is not included in this repository. The register's 82
environment/line entries and all nonempty labels were checked against this
source. Certification remains 22/82 statements and 13/31 lemmas.

## Verified evidence

- [Global Proj repair and absolute properness replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50427101714):
  14 successful jobs, including two independent checks of the 11 global Proj
  and four absolute properness declarations.
- [Actual correspondence replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50433322832):
  all six jobs successful. Both logs for each module were checked for every
  named declaration and permitted transitive axioms. Ten pointed section
  pullback, eight Euler coefficient Frobenius, and two quadratic quotient
  declarations passed.
- [Main aggregate, 1,363 declarations](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50433322836):
  success, including the verification and independent replay artifacts.

Integrate the eight newly double-replayed Euler declarations, bringing the
next aggregate audit target to 1,371. This is a target until the new full run
completes.

## Next independent verification

The following candidates are excluded from the aggregate import and audit
until both named strict replays succeed. They establish or approach specific
dependencies, without asserting manuscript certification.

| Statement | Modules | Scope and remaining dependency |
|---|---|---|
| Lemma 32 | AlgebraicTracePromotion | Promotion from the reference-place equivalence, using the given character and compatible traces. Actual Hilbert eigenform associated systems and arithmetic density remain inputs. |
| Lemma 22 | SectionIntegralRealization, SectionTowerPullback | Pointed section, lattice reduction, and compatible tower lifts. Identification with actual continuous lisse adic realizations remains. |
| Lemma 48 | LevelFiveGeometricConnectedness, LevelFiveCoefficientRealization | Geometric connectedness and explicit real/residue-field comparison. Motivic descent, genus computation, geometric RM, and motivic trace identification remain. |
| Proposition 19 | DenseEulerResidualComparison, EulerOpenFrobenius | Euler congruence, semisimplification, and coefficient Frobenius on the actual open Euler scheme. Proper-model comparison, arithmetic Lefschetz identification and density remain. |
| Lemma 37 | CyclotomicEulerEdge | Residual comparison on the specified cyclotomic subgroup with both integral quadratic lifts. Effective target identification and Hecke reciprocity remain. |
| Theorem 40 | PointwisePlacePropagation | Backward induction and comparison at all places from a one-place edge input. The actual automorphic edge step and application to the effective system remain. |

The archived theorem 40 states a pointwise criterion: terminal Hilbert
modularity up to finite-order twist and the cyclotomic residual
absolute-irreducibility condition at every nonterminal edge are its
hypotheses. Unconditional modularity removing these hypotheses is a
separate stronger goal. Lemma 32 presupposes the given Hilbert eigenform
and its reference-place comparison. It promotes this comparison to every
place. No manuscript certificate has been registered on the basis of
a conditional interface.


## First candidate replay follow-up

[Manuscript realization replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50453241607)
first replays of AlgebraicTracePromotion (5), SectionIntegralRealization (7),
SectionTowerPullback (8), DenseEulerResidualComparison (3), and
PointwisePlacePropagation (1) all passed with strict named audits.
Second replays remain necessary. Fix the explicit residual unit coercion in
CyclotomicEulerEdge and the generic ring-of-integers numeral conversion in
LevelFiveCoefficientRealization from the corresponding compiler errors.

Add LevelFiveLaurentGenus for the two surviving Laurent coefficient classes
of the odd summand. It is an algebraic quotient computation; actual
scheme-cohomological identification remains to be established.

The separate, pinned Chebotarev proof in ExternalChebotarevBridge already
constructs actual arithmetic Frobenius and proves conjugacy density.
ExternalContinuousPromotion uses that proof and the existing finite-character
factorization to compare all places without a supplied finite normal quotient.
ExternalEulerSemisimplification combines arithmetic density with the actual
residual inputs before semisimplification. Both remain candidates pending
the external port workflow. They do not establish the actual Hilbert
eigenform attachment or the geometric Euler trace realization.

The first EulerOpenFrobenius replay identified a scheme identity type mismatch in the proof of the inverse morphism. Explicitly unfold branchFreeScheme at that equality. The genus candidate now includes the images of both polynomial charts in the Laurent coefficient spaces. Full scheme Cech comparison remains open.

The first LevelFiveGeometricConnectedness job reached Lean and exposed category inference failures in the inner and outer scheme pullback statements. Explicitly annotate the pullbacks as Scheme and use their underlying topological spaces in the irreducibility and connectedness types. The repaired proof is still a candidate until both replays pass. All four first-replay proof failures now have proposed source repairs on main.

## Double-replay integration and next targeted repairs

The expanded 1,371-declaration aggregate and its independent replay
completed successfully in run [50454228093](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50454228093).
The targeted [run 50454228123](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50454228123)
passed 16/20 jobs. Both named strict audits passed for each of eight
unchanged modules (46 declarations): AlgebraicTracePromotion (5),
SectionIntegralRealization (7), SectionTowerPullback (8),
LevelFiveCoefficientRealization (6), CyclotomicEulerEdge (2),
DenseEulerResidualComparison (3), EulerOpenFrobenius (14),
PointwisePlacePropagation (1). Integrate these unchanged into the main
library, with individual proof-component checks and 1,417 unique named
aggregate declarations. The new aggregate is a target until both
aggregate checks finish.

The separately staged external Chebotarev [run 50453954900](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50453954900)
also passed the two named ExternalContinuousPromotion and the three
named ExternalEulerSemisimplification declarations.

Fix the remaining dependent pullback rewrite via the canonical
pullback.congrHom isomorphism, and correct the Finsupp.mapDomain_comapDomain
argument list and explicit coefficient goals in LevelFiveLaurentGenus.
Their sixteen named declarations still require both clean replays.
Add seven tower group-law/monodromy declarations for actual compatible
geometric lifts and six actual affine chart-coordinate declarations.
Neither module is in the main aggregate until both replays pass.
The external candidate ExternalPrimeTracePromotion uses actual
cofinite arithmetic Frobenius density and common algebraic traces
without requiring determinant data or finite-image characteristic-zero
representations. It is not an eigenform attachment theorem.

The remaining four candidate modules have two independent replays each.
The external candidate has its own pinned-port audit. Certification
remains 22/82, including 13/31 lemmas. Actual Hilbert eigenform-system
attachment, the lisse adic realization correspondence, scheme Cech
cohomology and geometric RM, actual geometric Euler trace evaluation,
and automorphic edge lifts remain unclosed. No new certificate is
registered on the strength of these component proofs.


## Integrate the second completed replay batch

At commit 7ec449ec1af8a28cae412b370a8a218523b6ea1f the full
1,417-declaration aggregate and independent replay passed
[50542027505](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50542027505).
All eight independent jobs in
[50542027503](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50542027503)
passed exact named audits with only the approved Lean axioms:
LevelFiveGeometricConnectedness (7), LevelFiveLaurentGenus (9),
LevelFiveChartCoordinates (6), SectionTowerMonodromy (7).
Integrate those 29 unchanged declarations and add their isolated jobs.
The new aggregate audit target is 1,446 distinct names; wait for both
aggregate checks before calling it a completed replay.

The external port run
[50533051590](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/50533051590)
passed six named independent arithmetic declarations, including
ExternalPrimeTracePromotion.promote_actual_prime_traces.

New candidate components (excluded from the main imports and audit):
- LevelFiveLocalizedBasis (15).
- LevelFiveOverlapCoordinates (3).
- LevelFiveActualCechQuotient (11).
- LevelFiveFunctionFieldDihedral (14).
- SectionStalkTower (9).
- EulerOpenPointRealization (15).
The localized basis and transition identify the genuine overlap ring
and its chart restriction maps as Laurent coefficient maps. The
actual Cech cokernel candidate computes the resulting two-chart quotient;
derived structure-sheaf cohomology and the genus theorem remain to be proved.
The dihedral function-field maps and symmetric deck identity are a precursor
to the actual geometric correspondence and Jacobian, not a Jacobian/RM
certificate. The inverse stalk-limit representation uses actual sheaf
transition maps but does not supply the lisse adic equivalence and topology.
The Euler open point equivalence connects actual ring-valued points to
the branch-free fibre equations; the proper-model and Lefschetz comparison
still remain.

External candidates ExternalQuadraticPrimeValues (3), ExternalActualPrimePath (1) are
tested in the pinned external port. They establish candidate arithmetic
prime values and backward propagation using actual arithmetic density,
retaining the automorphic edge premise. They do not assert Hecke
reciprocity or construct attached Hilbert eigenform representations.

The register remains unchanged: 22/82 manuscript statements, including
13/31 lemmas. None of the six outstanding full correspondences is registered.
