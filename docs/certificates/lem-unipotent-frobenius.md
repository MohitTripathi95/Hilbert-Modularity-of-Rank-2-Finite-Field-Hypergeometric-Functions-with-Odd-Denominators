# Certification: lem:unipotent-frobenius

Register ID 67. Original LaTeX, 1 November 2026, lines 3316–3330; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Exact statement and proof read directly. No unpublished source republished.

Proof commit a857b8552eb6fc37087dc3265d4a2f26d8e093f3; run 47618482857, integrated build and independent replay both successful (8964 jobs each, 181 distinct audited declarations). Main declaration `PaperIII.Manuscript67.unipotent_frobenius`. Transitive audit restricted to propext, Classical.choice, Quot.sound in both jobs. Lean/Mathlib v4.34.0 pinned manifest unchanged.

## Correspondence audit

The theorem quantifies over a finite field k and actual subgroup H of GL2(k), with U,A members. U ≠ 1 and IsNilpotent(U-1) are exactly nonidentity unipotence. nilpotent_matrix_sq_zero derives square-zero from Cayley–Hamilton rather than assuming it. The characteristic polynomial of A is literally irreducible over k. The proof constructs a k-rational basis for U and transports A to that basis. For every field embedding k→E, an H-invariant E-submodule in this scalar-extended basis is bottom or top. The change of basis is invertible over k and remains so over E; this is the usual basis-independent absolute irreducibility statement, including E = algebraic closure. There are no extra eigenline, diagonalizability, or group-image assumptions.

Certification is limited to the original lemma's mathematical implication under the explicit representation of its stated hypotheses. No surrounding theorem or literature input is certified by this entry.
