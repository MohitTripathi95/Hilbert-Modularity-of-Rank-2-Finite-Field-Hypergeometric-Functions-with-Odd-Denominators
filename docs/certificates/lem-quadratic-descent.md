# Certification: lem:quadratic-descent

Register ID 33. Original LaTeX, 1 November 2026, lines 1814–1827; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Source directly inspected and hash verified; unpublished source not republished.

Proof commit 477249d7d8b41b07b762d7afbdbf69b743f4ac8d; CI run 47627602613: all 39 components, integrated build (146013953268) and independent replay (146015029658) passed. Each full build: 8974 jobs, 255 distinct audited declarations. Pinned Lean/Mathlib v4.34.0. Transitive axiom audits of the following declarations in both full runs contain only propext, Classical.choice, Quot.sound.

- `PaperIII.CoefficientDescent.quadratic_galois_over_field`
- `PaperIII.CoefficientDescent.quadratic_descent_over_field`
- `PaperIII.CoefficientDescent.sign_map`
- `PaperIII.ManuscriptFields.quadratic_degree`
- `PaperIII.FinalFields.actual_real_abelian`
- `PaperIII.ManuscriptFields.conjugation_fixed_iff`

## Correspondence audit

The original rank-two characteristic-zero representations have isomorphic absolutely irreducible restrictions. Choose a basis of the first coefficient space and transport it to the second via the given restricted isomorphism. This gives the literal matrix equality he on the subgroup, not an extra assumption of equality in arbitrary fixed bases. extendMatrices realizes scalar extension of these rank-two matrices to AlgebraicClosure K as actual linear endomorphisms; the irreducibility instance of the extended restriction is precisely the source absolute irreducibility assumption. The proof needs only one of the two irreducibility hypotheses, since the restrictions are isomorphic. The base coefficient field K is arbitrary of characteristic zero, not required to be algebraically closed.

The verified quadratic_galois_over_field applies to an actual Galois tower A ⊆ B ⊆ Omega, with B/A Galois and degree 2. In the manuscript specialize A to the real cyclotomic field K_N, B to F_N, Omega to a common algebraic closure. ManuscriptFields.conjugation_fixed_iff identifies the inversion-fixed field, and quadratic_degree proves [F_N:K_N]=2 for N>2 with the actual inclusion algebra. In characteristic zero a quadratic field extension is Galois. Both absolute Galois groups use the same algebraic closure; the kernel of restriction to B consists exactly of automorphisms fixing B (the standard restriction-kernel identification). The verified proof uses actual Mathlib restriction homomorphism and surjectivity, and derives the order-two quotient from the degree rather than assuming a quadratic twist. No choice of a descent or Frobenius equality over K_N is assumed.

The Schur argument constructs the sign character on the order-two quotient. CoefficientDescent.sign_map shows its values agree under scalar extension, and injectivity of the matrix coefficient map descends the trivial/quadratic alternatives to the original coefficient field. The resulting equality in the transported bases gives the required isomorphism. The character factors through the finite Galois quotient and is continuous in the usual Krull topology. The last sentence of the source is the warning about ambiguity: the nontrivial quadratic character is trivial on G_F, so it cannot change the restricted trace function; no theorem asserting that arbitrary trace data implies isomorphism is claimed. This is a certification of the algebraic descent implication, with the stated standard Galois interpretation, not a formalization of profinite topology or the separate Chebotarev theorem.

No additional mathematical hypothesis beyond the source's common coefficient field, absolute irreducibility, restricted isomorphism and cyclotomic quadratic extension is used. Certification limited to this lemma.
