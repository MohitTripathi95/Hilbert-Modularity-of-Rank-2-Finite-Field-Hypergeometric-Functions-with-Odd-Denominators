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
published. The repository now targets Lean/Mathlib v4.34.0 and the exact dependency
revisions from the supplied archive. The migration is pending CI validation.
The previous build remains historical evidence only.

## Build evidence

Run 47582493870 built CharacterReduction and EulerCongruence successfully,
but failed in two arithmetic proofs. This commit repairs these build blockers
and adds three active-lemma proof candidates in BlockParameters.lean.
The new declarations still require CI and audit. No full statement has yet
been certified.

## v4.34.0 repair and path candidate

Run 47583835023 installed the pinned toolchain and reached project compilation, failing on two references to pow_eq_zero. Replaced these with nonzero-power contradiction arguments. Also corrected the coercion-sensitive parameter transport proof from run 47583633779. GeneralBlock.lean adds candidate exact rational denominator proofs through AddCircle, genericity and a finite-path theorem for supplied reduced representatives. The existence/uniqueness of transported labels and exact correspondence with GPRV's equivalence and (Irr) remain to be reviewed. No full certification is claimed until CI, audit and independent replay succeed.
