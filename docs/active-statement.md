# Active statement: Integral Euler congruence

**Source label:** prop:Euler-direct-congruence (Paper III).
**Status:** Active; not certified.

Previous statement lem:generalblock is certified; see
[its correspondence audit](certificates/lem-generalblock.md).
Only this proposition and its necessary dependencies are active.

## Checklist

- Recover exact hypotheses and conclusion from the original November 1 LaTeX.
- Verify character transport in the actual cyclotomic coefficient ring.
- Check integral Euler-sum definition, zero extension and ratio form.
- Establish exact Gauss/Jacobi normalization and comparison with the actual
  finite-field hypergeometric functions and residual representations as required
  by the source; do not count abstract interfaces as certification.
- Compile, audit all transitive axioms, review correspondence, independently replay.
- Update the register only after all checks pass.

Existing CharacterReduction.lean and EulerCongruence.lean are verified
components, not a full proof of this proposition. Baseline Lean/Mathlib
v4.34.0. Consult supplied AxiomProver archive selectively, checking
transitive dependencies.

## Source-grounded campaign

The original November 1 LaTeX (SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee) was inspected directly at lines 664–947. The proposition requires all three conclusions: exact effective GPRV normalization, integral complete-block congruence, and residual semisimplification over F_N. Its five steps are actual Euler exponents and sum, Fourier expansion over every character, exact Gauss/Jacobi factors and motivic normalization, integral reduction, then Frobenius comparison/Chebotarev/Brauer–Nesbitt. No reduction of 1/(1-q) is allowed.

ActualEuler.lean introduces genuine Mathlib MulChar sums, a ratio/three-factor identity, and a prime-ideal congruence in the ring of integers of a common number field. It reuses audited pointwise lemmas and derives the residue characteristic from ideal membership. The source/target characters are related by an actual power in the character group. Proofs are candidates until CI and audit complete. The actual residue-character construction/embedding, GPRV normalization (including special Fourier indices and motivic factors), and Galois comparison remain open. The supplied AxiomProver EulerSum.lean and FiniteField.lean were inspected; their algebraic identity and generator formulas guide subsequent work, but no admitted literature inputs are imported. This is not certification of the proposition.
