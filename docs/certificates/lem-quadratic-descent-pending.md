# Correspondence review: lem:quadratic-descent (not yet certified)

Register ID 33; original LaTeX lines 1814–1827; SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Source read directly. Run 47623712829 at 89dceef0ce2e0d945cd13481b35e037d13b83db5 strictly verifies FinalDescent.quadratic_galois_descent and quadratic_quotient_descent, in integrated and independent builds (250 declarations, 8973 jobs each). The actual degree-two Galois restriction and its sign character are proved. However the source allows characteristic-zero coefficient fields without assuming algebraic closure. The present theorem assumes IsAlgClosed K. The remaining gate is to use the absolute irreducibility of the scalar-extended restriction to recover the isomorphism over the original coefficient field, or prove Schur's scalar conclusion directly using base change and injectivity. The actual real/full cyclotomic specialization should also be assembled. Do not increase the certification register on the basis of this partial review.

## Candidate for remaining gate

CoefficientDescent.lean defines actual matrix scalar extension to AlgebraicClosure K, applies verified quadratic_quotient_descent, proves compatibility of the two sign characters under the original coefficient embedding, and descends the two possible matrix equalities using injectivity. The Galois version uses the actual restriction map. The common restricted basis is obtained by transporting a basis through the given isomorphism in the manuscript; no equality of representations in arbitrary fixed bases is presumed. Candidate requires build, independent replay and final correspondence review. Cyclotomic specialization uses the already verified actual quadratic_degree and cyclotomic abelianity, with identification of absolute Galois subgroup via restriction kernel; this final correspondence still needs review. Register unchanged at 7/31.

## Resolved

The coefficient-field candidate passed all checks at 477249d, run 47627602613. The final correspondence review is recorded in [lem-quadratic-descent.md](lem-quadratic-descent.md). This earlier pending report is retained as history, not a current blocker.
