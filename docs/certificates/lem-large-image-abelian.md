# Certification: lem:large-image-abelian

Register ID 59. Original LaTeX, 1 November 2026, lines 2908–2928; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Exact statement and proof read directly. No unpublished source republished.

Proof commit a857b8552eb6fc37087dc3265d4a2f26d8e093f3; run 47618482857, integrated build and independent replay both successful (8964 jobs each, 181 distinct audited declarations). Main declaration `PaperIII.Manuscript59.large_image_abelian`. Transitive audit restricted to propext, Classical.choice, Quot.sound in both jobs. Lean/Mathlib v4.34.0 pinned manifest unchanged.

## Correspondence audit

The source abelian Galois quotient is represented by a group homomorphism q to a commutative group, with G_L = ker q. This is the group-theoretic setting explicitly used in the original proof, not an added restriction on the extension. rho is an actual homomorphism into GL2(k), k finite with card >3. The source SL2 containment is literally containment of the range of Mathlib's SpecialLinearGroup.toGL. The theorem derives the commutator containment in ker q, uses verified perfectness of SL2 and proves the image inclusion in (ker q).map rho. For every field extension and every invariant submodule it proves bottom or top, using the actual upper and lower elementary matrices. This is stronger than irreducibility over the algebraic closure. The arithmetic specialization takes q to the canonical Galois quotient from the stated finite abelian extension; no construction of absolute Galois groups, topology, or general Galois correspondence is asserted by this certificate. Continuity is unused in the algebraic implication and hence poses no extra requirement.

Certification is limited to the original lemma's mathematical implication under the explicit representation of its stated hypotheses. No surrounding theorem or literature input is certified by this entry.
