# Run 22 targeted repair — 2026-12-07

Baseline b09b0cb03df624de65eb6faedbc06b3b533fdc12. Chebotarev Run 22 (47776625569, job 146485320587) failed while elaborating the new arithmetic bridge. The standalone external proof and earlier verified checkpoint remain unchanged. Internal Run 79 (47776625407) had 82 successful component jobs, integrated build running, and no reported component failures at inspection.

Two root causes:
1. Line 637: missing Decidable instance for the conjunction of primality and nonzero ideal. Explicit classical decidability in chosenArithmeticFrobenius and its specification.
2. Line 681: a purely algebraic polynomial calculation called scalar_twist_charpoly whose section variables retain unnecessary TopologicalSpace instances. Instead expand the rank-two characteristic polynomial directly with the already audited twist_trace and twist_det identities, avoiding additional mathematical hypotheses.

No changes to mathematical statements, permitted axiom policy, source manuscript, or certification register. New verification required before claiming these repairs pass. No attempt to classify elaboration-generated sorry diagnostics as verified proofs.
