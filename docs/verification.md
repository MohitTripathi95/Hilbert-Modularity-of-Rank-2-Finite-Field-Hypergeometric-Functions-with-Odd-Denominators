# Verification policy

A manuscript statement is certified only when its actual mathematical objects, hypotheses and conclusion have been translated faithfully, its Lean proof compiles, its transitive axiom set is approved, and its correspondence with the original manuscript has been reviewed. The approved axiom set is propext, Classical.choice, Quot.sound. No custom axioms, admitted proofs, or strengthened assumptions are allowed to discharge a full statement.

A successfully compiled elementary component is not a certification of the larger statement. Imported mathematical results must have a verified proof, or remain explicit unresolved dependencies; conditional interfaces are not unconditional results. Introductory restatements must be cross-referenced to their underlying results rather than double-counted.

## First proof components

| Declaration | Manuscript anchor | Scope |
|---|---|---|
| block_parameter_difference | lem:generalblock | Rational parameter identity only |
| trace_obstruction | lem:genericresidual | Field obstruction only |
| frobenius_square_trace | thm:finitefield-hilbert-hecke | Entrywise identity only |
| level_three_discriminant | prop:threeanchor | Rational simplification only |
| eulerSum_reduction | prop:Euler-direct-congruence | Termwise reduction of three factors implies reduction of sum |

## Outstanding infrastructure

- Cyclotomic character reduction and Gauss/Jacobi normalization.
- Integral Levelt monodromy and residual representation comparisons.
- Actual cyclic curves, relative cohomology, projectors, specialization and thin sets.
- Terminal level-three and level-five modularity.
- Quadratic descent, cyclic base change, modularity lifting and path induction.
- All manuscript-level trace identities, numerical examples and independent replay.

External results from GPRV, BCM, Arthur–Clozel, Allen–Khare–Thorne, elliptic modularity and Paper II require separate proof or dependency evidence. No claim that these results are presently available in Lean is made.
