# Nine-lemma certification-directed campaign

Source: November 1 manuscript SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee, directly reopened at exact statements and proofs (IDs 11,33,34,35,38,42,59,67,71). AxiomProver source files RankTwoDuality, UnipotentBasis, Cyclotomic, RealCyclotomicQuadratic, CyclotomicBaseChange, Schur, QuadraticCoefficientDescent, OddInvolutionCoefficientDescent and SemisimpleBaseChange inspected; no admitted source imported. Mathlib pinned unchanged. Previous integrated build and independent replay run 47610898660 each passed 8951 jobs and 139 audited declarations. All previous modules unchanged. 

| ID | Target | New proof components | Remaining manuscript-level gate |
|---|---|---|---|
| 67 | Unipotent Frobenius | Actual invariant submodule proof in rational basis over every extension | Connect to actual subgroup H and standard scalar-extension basis; review equivalence of unipotence and square-zero in rank two |
| 71 | Betti oddness | All indexed real places and dual/twist sign | Comparison with actual Galois action via the given comparison equivalence, including Hodge line nonzero and finite-order character |
| 11 | Duality | Actual determinant character, scalar twist and intertwining equivalence in chosen basis | Canonical determinant-line tensor identification and independence of basis |
| 42 | BCM/GPRV normalization | Published rank-two summand and exact displayed expression | Check both source definitions, generator/cardinality specialization and exact parameter h=(q-1)/3; no extra point-count theorem asserted |
| 35 | General fields | Actual trace-adjoin fields, inclusion for divisors, abelian tower-top argument | Show actual maximal real field correspondence, cyclotomic Galois instance and cyclic tower |
| 33 | Quadratic descent | Schur from actual irreducibility, pointwise scalar comparison, sign character dichotomy | Assemble multiplicative character from pointwise scalars; transport restriction isomorphism and descend coefficient field |
| 34 | Residual quadratic descent | Same Schur in arbitrary characteristic, field nesting and primitive-root inversion, quadratic sign | Actual quadratic field degree and equality K(zeta_l)=F; residual semisimplified restrictions; comparison and oddness |
| 59 | Perfect residual images | Actual SL2 perfectness in card >3 and generic commutator restriction | Instantiate actual SL2 -> GL2 inclusion, abelian quotient and prove absolute irreducibility of natural action |
| 38 | Oddness transfer | Explicit graded matrix determinant comparison and integral involution transfer | Identify actual stable-lattice semisimplification and edgewise descent |

32 new declarations across nine independently tested module lanes; shared dependencies are compiled in their respective lanes. All are candidates, not certificates. No register change until exact source correspondence, full proof, strict axiom audit and independent replay. The current goal is 10/31, not a promise that all nine are complete. 
