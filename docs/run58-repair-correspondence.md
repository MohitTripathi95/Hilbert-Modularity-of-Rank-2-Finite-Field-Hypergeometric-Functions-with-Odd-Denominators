# Lemma 46 correspondence review and arithmetic port round 3

Authoritative manuscript reopened: Lemma 46 lines 2378–2410, Lemma 9 lines 353–370, Lemma 32 lines 1796–1812, Lemma 37 lines 1938–1981. No changes to manuscript.

Lemma 46:
- finite fields and extension: Field K/L, Algebra K L, Fintype K/L; finite-dimensional and Galois instances are automatic properties of finite field extensions, not extra mathematical hypotheses;
- odd characteristic: (2:K) ≠ 0;
- absolute irreducibility: actual matrix scalar extension to AlgebraicClosure L, audited by Run 58;
- all trace values in K: explicit existential for each g;
- Frobenius intertwiner over L: previously verified;
- linear d-th iterate and scalar Schur endomorphism: actual scalar commutant passed Run 58;
- fixed scalar and norm correction: repaired final iteration identity and Frobenius coercion;
- conclusion: a basis of L² and a K-valued matrix monoid homomorphism. A group-source monoid homomorphism gives invertible matrices via g⁻¹, so the statement is equivalent to a GL₂-valued representation; the basis gives conjugacy. No continuity/finite-image premise needed here.
- Certification pending exact final theorem build, audit and independent replay; no promotion now.

Chebotarev: native replay 47700934624 remains strictly verified. Port Run 2 failed in Frobenius and IdealCongruenceCount; preserve the old pair-based ramification index (now ramificationIdx') so the bottom ideal convention is unchanged, use modern index only via nonzero-prime comparison. Update ring-embedding, cardinality, Lipschitz, ideal-inclusion APIs. Both repaired modules are targeted in one Lake build so independent dependencies can be scheduled in parallel without two Lake processes writing the same build directory. Audit all external and bridge declarations before main root import.

Arithmetic: added density-one intersection via positive density and disjoint-union contradiction, finite Galois residual trace comparison (9), finite-quotient compatible-polynomial promotion (32), and edge restriction comparison (37). These are candidates; the finite-to-absolute Galois passage and actual motivic trace/automorphic compatible systems and Hecke-character correspondence remain unproved. Finite comparison is not certification of the original general manuscript statements.
