# December 23 revised manuscript: eight-track deployment

Source: author's private `Hilbert_Modularity_Odd_Denominators_Numbered_Revised.tex`, revision December 20, SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f` checked directly on December 23. Source is not published. The seven existing revised certificates and 1,446-declaration aggregate are unchanged. All work below is candidate work until both independent strict replays pass; the revised register remains 7/64 entries, 5/34 lemmas.

| Track | Revised anchor | Candidate / repair submitted | Remaining mathematical gate |
|---|---|---|---|
| 1 | Lemma 2.10 | RevisedElementaryDescent: simultaneous signs and character of a finite elementary abelian quotient | Construct quotient action on actual restricted Hom, prove nonvanishing from semisimplifications, obtain an isomorphism from irreducibility, and audit cyclotomic specialization |
| 2 | Lemma 6.2 | RevisedArbitraryRankLattices: arbitrary-rank conjugacy invariance of characteristic polynomials, coefficient reduction and finite joint residual image | Actual arbitrary-rank stable integral lattice bases and modular Brauer–Nesbitt/semisimplification |
| 3 | Lemma 2.9 | ExternalRevisedPromotion: single finite normal quotient twist and distinct finite bad-prime sets at each place, actual Chebotarev promotion | Exact correspondence to attached Hilbert eigenform system; no construction or external theorem silently assumed |
| 4 | Lemma 6.3 | SectionStalkTower: fix dotted notation for actual stalk functor object and morphism maps; inverse tower and equivariant projections | Topological integral lisse adic realization and specialization comparison |
| 5 | Lemma 7.11 | LevelFiveLocalizedBasis, OverlapCoordinates, ActualCechQuotient, FunctionFieldDihedral repairs; ExternalRevisedLevelFive: actual arithmetic residual descent over real level-five field, conditional trace-field inclusion and residue-size bound | Geometric GPRV descent and trace-field inclusion, derived cohomology / geometric RM if needed |
| 6 | Proposition 3.3 | EulerOpenPointRealization: close definitional coercion equality; recheck actual open Euler points and external residual congruence | Geometric Frobenius/Lefschetz realization and exact good-prime trace identity |
| 7 | Lemma 7.1 | ExternalRevisedCyclotomicEdge: chosen actual cofinite arithmetic primes on the cyclotomic restriction kernel and Euler congruences at one coefficient prime, then quadratic descent | Actual effective motivic specialization/semisimplification correspondence; Proposition 3.3 |
| 8 | Proposition 5.1 | RevisedInertFibreCount: plus-one exponent fibre root count, weighted contribution, and norm-fibre ratio inversion | Proper quotient geometric action, twisted Lefschetz trace, coefficient character and Hecke interpretation |

Additional shared repair: ExternalActualPrimePath records the actual number-field instance for each real cyclotomic field (previous CI failed at lines 38, 40, 57). This serves Theorem 7.2's path iteration, not unconditionally modularity.

Repairs grounded in failures of run 50560344157 (EulerOpenPointRealization line 46, SectionStalkTower line 34 onward, LevelFiveLocalizedBasis lines 30/34/43, LevelFiveFunctionFieldDihedral lines 46/124) and external run 50560344112. The localized overlap scalar instances explicitly refer to the existing localization algebra; all are audited. The two dependent overlap and Čech modules retry after the basis fix. No proof has been marked certified based on the repairs.

## Replay policy
Existing realization workflow runs nine independent modules twice, fail-fast false. External Chebotarev workflow runs two clean independent port-and-integrate jobs with eight modules checked individually; exact pinned upstream and Mathlib hashes and strict declaration audit preserved. No new imports into PaperIII.lean or aggregate audit until both clean replays pass. Only propext, Classical.choice, Quot.sound allowed. No new assumptions represented as certified statements, no source publication.

The local executor does not have Lean/lake installed, so GitHub CI is the compilation gate. These are uncompiled candidates; errors may require further targeted repairs. Shared mathematical interfaces (notably actual motivic trace inputs) are not manuscript certificates. Review actual logs before any subsequent integration or certification.
