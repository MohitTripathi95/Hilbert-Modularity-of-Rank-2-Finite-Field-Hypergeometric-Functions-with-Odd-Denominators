# Parallel lemma campaign

All 30 remaining lemma entries are registered. Source: original November 1, 2026 manuscript (SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee). IDs are register IDs. Dependencies distinguish required prior results, shared infrastructure and contextual references. They are proof-planning judgments, not a claim that literature inputs are formalized.

| ID | Source label | Lane | Dependencies | Remaining infrastructure | Component |
|---|---|---|---|---|---|
| 9 | `lem:residualtraces` | residual | none; proposition 19 is application | Chebotarev and positive-characteristic Brauer–Nesbitt | FrobeniusComparison |
| 10 | `lem:finitetwists` | automorphic | none | class field theory and automorphic twisting | not yet implemented |
| 11 | `lem:automorphic-duality` | linear | none | canonical exterior square and determinant twist | LemmaDuality |
| 12 | `lem:twistbookkeeping` | automorphic | 10; contextual 19,37 | finite characters; de Rham; ramification; residual automorphy | LemmaTwists |
| 13 | `lem:rankonezero` | automorphic | none | local algebraicity; global class field theory; ray class finiteness | not yet implemented |
| 15 | `lem:admissibletriple` | monodromy | none | integral triple; exact order; rigidity and labelled embeddings | LemmaMonodromy |
| 16 | `lem:symmetric-gprv-direct` | normalization | 17 shared arithmetic | stabilizer; Euler exponents; Jacobi correction; kappa; motivic descent | LemmaParameters |
| 20 | `lem:integralcomparison` | residual | none | stable lattices and Brauer–Nesbitt | FrobeniusComparison |
| 21 | `lem:Euler-lisse-construction` | geometry | none | tame cyclic family; smooth proper base change; integral lattice | not yet implemented |
| 22 | `lem:lisse-specialization` | geometry | 20 shared lattice argument | lisse pullback and fibre comparison | not yet implemented |
| 23 | `lem:genericresidual` | monodromy | 20; 15,16 shared infrastructure | GPRV Levelt comparison; root reduction; lattice independence | LemmaMonodromy |
| 24 | `lem:finitecoverspecialization` | geometry | none | finite cover with constants; Hilbert irreducibility | not yet implemented |
| 27 | `cert:target-arithmetic-precise` | geometry | 21,22 shared; contextual theorem 25 | prime-to-ell projector; proper smooth base change; motivic identification | not yet implemented |
| 32 | `lem:promotion` | automorphic | 9 shared method | compatible systems; Chebotarev and characteristic-zero Brauer–Nesbitt | not yet implemented |
| 33 | `lem:quadratic-descent` | descent | none | Schur and quadratic quotient | LemmaTwists |
| 34 | `lem:residual-quadratic-descent` | descent | 33 shared Schur argument | cyclotomic field; residual Schur; semisimplification | LemmaTwists |
| 35 | `lem:generalfields` | descent | none | cyclotomic inclusions and abelian cyclic towers | not yet implemented |
| 36 | `lem:cuspidalbasechange` | automorphic | 20 shared lattice argument | base change; self twist; induction; compatibility | not yet implemented |
| 37 | `lem:edgebookkeeping` | descent | 19,34 | common coefficient prime; congruence and quadratic descent | not yet implemented |
| 38 | `lem:oddness-edge` | linear | 37 application only | determinants under reduction and semisimplification | LemmaOddness |
| 41 | `lem:three-trace-comparison` | terminal | 42; proposition 14 | GPRV traces; BCM point count; elliptic cohomology; density | not yet implemented |
| 42 | `lem:BCM-GPRV-normalization` | normalization | none | periodic Gauss indices and exact comparison of definitions | LemmaParameters |
| 46 | `lem:finitefielddescent` | residual | 9 shared Brauer–Nesbitt | finite-field descent; Hilbert 90; norm | not yet implemented |
| 48 | `lem:fivefield` | terminal | 46; 16 shared stabilizer | GPRV descent; level-five field; inertness of 3 | LemmaParameters |
| 59 | `lem:large-image-abelian` | residual | none | perfectness SL2; abelian restriction; irreducibility | not yet implemented |
| 67 | `lem:unipotent-frobenius` | monodromy | none | unique rational unipotent eigenline; irreducible charpoly | LemmaMonodromy |
| 71 | `lem:Betti-oddness` | linear | none | real Hodge pieces; comparison and determinant | LemmaOddness |
| 72 | `unlabelled:3640` | geometry | 71 shared determinant; contextual theorem 31 | labelled coefficient-equivariant Betti comparison | LemmaOddness |
| 75 | `lem:certified-interface` | residual | 13 | Schur intertwiner; descent; finite-order algebraization | LemmaTwists |
| 76 | `lem:labelled-geometric-source` | geometry | 15; definition 7 | Darmon RM; rigidity; GPRV geometric realization | LemmaMonodromy |

Five new independent Lean component jobs run alongside the existing proposition lanes. Shared dependencies are developed once. Entries without code remain queued. Full lemma certification requires exact source correspondence, successful CI, strict transitive axiom audit and independent replay. No automatic certification from helper counts. No manuscript text or full archive is published.
