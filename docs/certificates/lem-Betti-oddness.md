# Certification: lem:Betti-oddness

Register ID 71. Original LaTeX, 1 November 2026, lines 3559–3588; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Exact statement and proof read directly. No unpublished source republished.

Proof commit a857b8552eb6fc37087dc3265d4a2f26d8e093f3; run 47618482857, integrated build and independent replay both successful (8964 jobs each, 181 distinct audited declarations). Main declaration `PaperIII.Manuscript71.betti_oddness`. Transitive audit restricted to propext, Classical.choice, Quot.sound in both jobs. Lean/Mathlib v4.34.0 pinned manifest unchanged.

## Correspondence audit

The manuscript assumes a rational two-dimensional Betti space and the comparison at every real embedding. Index I ranges over those real places, c gives their involutions, B is the rational matrix of real conjugation. F is a complex-linear endomorphism, not conjugation of scalars; hcomp represents complexification in a basis. P,Q represent the two disjoint Hodge summands, with a nonzero vector in P and F(P)⊆Q; these conditions follow from Hodge numbers 1,1 and the source swap assumption. hF is the involution property. hB represents the given Betti–étale comparison up to arbitrary invertible basis change S. The proof constructs the Hodge swap basis, obtains determinant -1, transports it through the rational matrix and conjugation, and concludes the sign at each place. The separate audited betti_oddness_dual_twist proves the proof's concluding dual/scalar-twist sign for c²=1. This is the conditional two-dimensional realization lemma, not an assertion of motive existence or the higher-dimensional labelled coefficient comparison in lemma 72. The generic indexed linear-algebra statement specializes to every real place under the original comparison hypotheses.

Certification is limited to the original lemma's mathematical implication under the explicit representation of its stated hypotheses. No surrounding theorem or literature input is certified by this entry.
