# Active statement: One complete block per edge

**Source label:** lem:generalblock (Paper III, manuscript lines 603–630).
**Status:** Active; not certified.

Exactly one manuscript statement is active. The previously drafted Euler
congruence components are retained as checkpoints, not active independent
targets. Complete this lemma before moving to another statement.

## Certification checklist

- [ ] Define the symmetric datum and componentwise prime-equivalence with actual rational parameters.
- [ ] Construct the transported numerator at each edge, including canonical representative and primitivity.
- [ ] Prove the rational parameter difference is an integer divided by the removed prime power, and the complementary difference is its negative.
- [ ] Prove genericity modulo integers.
- [ ] Prove the three GPRV Euler irreducibility differences have exact reduced denominator at every vertex.
- [ ] Combine these results along a finite complete-block path, retaining all original hypotheses.
- [ ] Compile, audit transitive axioms and review fidelity to the LaTeX.
- [ ] Replay independently, then update register and select next dependency-ready statement.

## Reuse

The user supplied an AxiomProver prime-denominator library, with 973 Lean
source files and Lean/mathlib v4.34.0. Its Hypergeometric/Parameters.lean
provides a useful reference for symmetric datum, genericity and exact
parameter order. It explicitly contains admitted literature inputs elsewhere,
so no imported theorem is automatically certified. Only targeted, attributed
adaptation is planned; the entire archive and unpublished manuscript are not
published. Current repository baseline remains v4.19.0 pending compatibility
tests.

## Build evidence

Run 47582493870 built CharacterReduction and EulerCongruence successfully,
but failed in two arithmetic proofs. This commit repairs these build blockers
and adds three active-lemma proof candidates in BlockParameters.lean.
The new declarations still require CI and audit. No full statement has yet
been certified.
