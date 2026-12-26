# Revised Lemma 6.2 — lem:integralcomparison

Private revised manuscript lines 1918–1926, SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

## Specialization to the two reductions

The Lean theorem treats any ring S and module M, with an injective linear endomorphism f preserving A and B and finite quotients M/fA and M/fB. The following application to the manuscript is a written mathematical correspondence.

Put R = O(E′), choose a uniformizer π and write k′ = R/πR. Extend each lattice to R if necessary. In a lattice basis this replaces the original coefficient ring by R in each coordinate, and reduction replaces each action matrix by its residue over k′. Thus this gives exactly the original reductions after residue field extension. Transport one lattice through the given equivariant isomorphism over E′. Denote the resulting full stable lattices in the common vector space by A and B.

Take S = R[Γ], M = A+B, and f multiplication by π. Stability gives S-submodules. Centrality gives linearity and the ambient vector space gives injectivity. Both inclusions πA ⊆ A and πB ⊆ B hold. Express a finite R-generating set of M in an A-basis. Clearing all denominators gives πⁿM ⊆ A for some n ≥ 0. Hence M/πA is a quotient of finitely many copies of R/(πⁿ⁺¹), finite because each successive layer is the finite field k′. Repeat with a B-basis.

The checked theorem constructs composition series on [πA,A] and [πB,B] and an S-linear equivalence of the products of their successive factors. Quotient and inverse image identify the first interval with the submodules of A/πA, preserving covers. For πA ⊆ X ⊆ Y ⊆ A the canonical map Y/X → (Y/πA)/(X/πA) is bijective by lifting representatives and testing membership in X. The same holds for B. Thus the factors are exactly the simple factors of the reductions. Their actions factor through S/πS = k′[Γ], so the equivalence is k′-linear and Γ-equivariant. The products are finite direct sums and give the semisimplifications by Jordan–Hölder. This requires neither a rank bound nor a trace criterion. The argument works for any Γ, hence also for the specified geometric fundamental group.

## Verification

Proof commit `6af679796b4bf0cf6bf26d5b950ce6843fb9d28d`, module `PaperIII/LatticeConclusion.lean`. Both jobs in run 51864923899 checked all 3 declarations in `PaperIII/Audit_LatticeConclusion.lean` with only propext, Classical.choice and Quot.sound.

- [LatticeConclusion / replay 1](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51864923899/job/160348296616)
- [LatticeConclusion / replay 2](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51864923899/job/160348296619)
