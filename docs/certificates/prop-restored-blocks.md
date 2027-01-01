# Proposition 78 — certified

Register ID 78; source lines 4135–4151, original Nov 1 manuscript reopened directly. Recorded source SHA256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee (not freshly hashed). Source unchanged.

Run 85 (47796924495), component job 146552902499 successfully audited ParallelElementary.exact_block_arithmetic. Its integer numerators and integer modular congruence give an integer c with the rational difference c/ell^f and complementary difference -c/ell^f. The source's positive denominators and prime ell are sufficient; the coprimality condition is unnecessary for this implication.

New theorem ManuscriptPropositions66And78.proposition78 supplies the explicit denominator N, equality N=ell^f*d, middle rational expression, actual subring membership (primeLocalization ell = Subring.closure {1/ell} in Q), and a common integer witness for both parameters. The stronger statement needs only ell,d positive; coprimality and oddness are not used. No automorphy input. This is the proposition itself, not its later numerical examples. 

## Final verification evidence
Proof commit 9b718e828f611174d0b76055f8c5fc766438e912. Dedicated workflow run 47907496831 completed successfully. Both independent runners (146935812753 and 146935813339) compiled 8963 build jobs each, audited all seven declarations and accepted only propext, Classical.choice, Quot.sound. No errors or unapproved axioms. Original source lines reopened for this final review. The integrated full-library Run 87 is still queued, but the dedicated independent clean statement-level replays suffice for these individual statements, with all their transitive dependencies. The register is promoted to certified for this statement only.
