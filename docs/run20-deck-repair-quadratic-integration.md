# Run 19/20 repair and quadratic integration

Both Run 19 Euler deck replays failed at lines 29 and 112. Run 20 replay 1 reproduced both diagnostics. Replace the dependent eulerPolynomial rewrite with explicit eval₂ expression, following ArchiveEulerScheme.root_equation; replace reverse Spec rewrites with an explicit contravariant composition using Spec.map_comp and the proved ring-hom composition identity. Statements are unchanged. Fresh replays required.

Run 20 quadratic restriction replays 148328878527 and 148328878690 both passed, 8927 build jobs and nine audited declarations each, only propext, Classical.choice, Quot.sound. Integrate the nine declarations into the main library and audit; target 795 total, pending integrated replay. Lemma 37 is not certified: actual representation restriction/trace comparison and finite-order Hecke lift are still required. No manuscript register change.
