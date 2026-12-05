# Campaign 1 — Integral Euler congruence

Source: Proposition `prop:Euler-direct-congruence`, especially Step 4.
Status: proof candidates submitted, pending compilation and audit.

The file `PaperIII/CharacterReduction.lean` implements the characteristic-p
root argument, reduction of roots of order dividing p^a*d, exponent transport
modulo d, zero extension, and the finite Euler sum in the ratio form used
in the manuscript.

The generic ring homomorphism represents reduction at the coefficient prime.
The field characteristic and root-value conditions are explicit hypotheses,
not admitted axioms. The specialization to the actual cyclotomic coefficient
ring and its residue map, exact character identification, Gauss/Jacobi
normalization, and residual Galois comparison remain to be integrated.

This is not yet a certification of the full proposition.

## Build repair

Initial run 47582279950 installed Lean 4.19.0 successfully but stopped
because lean-action required a lake-manifest.json. The new workflow
resolves dependencies before compilation and preserves the generated
manifest and audit output as artifacts. The manifest should be committed
once its contents are available.
