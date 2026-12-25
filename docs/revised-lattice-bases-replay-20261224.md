# Revised stable-lattice bases and semisimple restriction replay, December 24, 2026

Proof head ecc894c1f19edfe72be96dafd06987152cfce21c; focused run 51710252379: two stable-lattice jobs succeeded (159852462606, 159852462781), two semisimple-restriction jobs failed (159852462269, 159852462700). Both successful logs print exactly the following names, only propext, Classical.choice, Quot.sound; Lean v4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
- PaperIII.RevisedStableLatticeBases.stableIntegralMatrix_realizes
- PaperIII.RevisedStableLatticeBases.actual_stable_lattices_residual_charpoly

The integration retains all 1543 previous and all 1446 original audit targets, adding exactly two for 1545 unique targets. These prove actual integral basis realization and residual characteristic-polynomial equality; not arbitrary-rank semisimplification independence.

Both failed logs report line 93:32, application type mismatch: hT.right expects an explicit Subrepresentation before the strict inequality. Repair hT.2 hlt to hT.2 (T ⊓ U) hlt. No theorem statement or assumptions changed. The repair remains a candidate outside aggregate imports and audit until strict double replay.

Aggregate run 51710252309 still active when checked; do not move main until it finishes. Revised register stays 7/64, 5/34 lemmas. Private source materialization/read unavailable; no new source fidelity assertion. No new mathematical error identified in reviewed lattice argument or the semisimple restriction repair. Lemma 2.10 still needs actual semisimplification equivalence/continuity, Lemma 6.2 needs actual factor cancellation or Brauer–Nesbitt.
