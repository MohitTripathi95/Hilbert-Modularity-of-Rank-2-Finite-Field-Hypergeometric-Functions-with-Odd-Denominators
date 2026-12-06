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
