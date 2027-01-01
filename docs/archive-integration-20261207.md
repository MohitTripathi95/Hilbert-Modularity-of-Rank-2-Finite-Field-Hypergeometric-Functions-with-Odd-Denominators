# Selective archive integration and manuscript certification

Original November 1 source reopened for IDs 66, 78, 15. Propositions 66 and 78 independently certified at proof commit 9b718e828f611174d0b76055f8c5fc766438e912, Run 47907496831. Both clean replay jobs passed all seven audits, 8963 build jobs each. Register 13/82 including 11/31 lemmas and 2/21 propositions. Full integrated Run 87 queued at inspection.

Author-supplied Hilbert-Modularity-Lean-Formalization (2).zip inspected directly; pinned Lean v4.34.0. Selective source import closure scans (source-only, not kernel proof):
- Monodromy/Admissible: 3 local modules, no sorry/admit token detected.
- Monodromy/Rigidity: 3, no sorry/admit token detected.
- Hypergeometric/EulerCover/Integrality: 24, no sorry/admit token detected.
- EulerCover/Cohomology: 37, no sorry/admit token detected.
- EulerCover/SchemeSpecialization: 24, no sorry/admit token detected.
- EulerCover/ExponentCohomology: 42, no sorry/admit token detected.
- RepresentationTheory/CoefficientLattice: 7, no sorry/admit token detected.
- RepresentationTheory/IntegralBaseChange: 9, no sorry/admit token detected.
- RepresentationTheory/NumberFieldCompatibleSystem: 26, no sorry/admit token detected.
- RepresentationTheory/PromotionFiniteSet: 30, no sorry/admit token detected.

ArchiveAdmissible adapts the semisimple finite-order construction, actual special-linear triple, invariant-submodule and admissibility proofs to existing Paper III matrices. Eight declarations submitted for independent component verification. Actual GPRV local conjugacy and geometric rigidity must still be supplied, so Lemma 15 is not certified. Algebraic rigidity and Euler geometric modules are next selective ports; do not publish the entire archive. All archive dependency scans are preliminary, not an axiom audit. No archive literature admissions imported. Source manuscript unchanged.

ArchiveRigidity now ports the square-zero basis, simultaneous normal form, trace determination and conjugacy of two unipotents, plus the third-matrix trace equality. Eight additional audited candidates submitted. Algebraic conjugacy is not yet GPRV geometric local-monodromy correspondence. Total 16 archive-derived declarations submitted across two parallel jobs.
