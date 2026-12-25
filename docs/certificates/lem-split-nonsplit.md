# Lemma 6.11 — split and nonsplit characteristic polynomials

Revised register label `lem:split-nonsplit`. Checked the private December 20 source, lines 2236–2243 and proof through 2253. SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

## Correspondence

The main result is `PaperIII.Revised611.irreducible` in `PaperIII/RevisedProof611.lean`. Take K to be the algebraic closure and the subfield to be the image of the finite coefficient field. The proof works over any ambient field. Forgetting units gives the matrix monoid homomorphism used in Lean. Conversely each group element maps to an invertible matrix with inverse the image of its inverse.

For a two by two matrix A the characteristic polynomial is X² − tr(A)X + det(A). The two distinct roots a and b give exactly the hypotheses ha, hb, hab, hs and hd by comparison with (X − a)(X − b). For the second matrix B irreducibility of the quadratic over the subfield excludes every root there. This is the hypothesis hn using the explicit polynomial evaluation in `Revised611.root`. No determinant assumption beyond the split polynomial identity is needed. The hypothesis tr is over all group elements, including the product of the witnesses.

The checked proof takes an arbitrary stable K-subspace. A nonzero proper one has dimension one, hence supplies a common eigenvector. The coordinate proof in `no_common_line` handles either first coordinate, derives the quadratic equations and the product trace identity, and uses `TenTracks.trace_pair_mem` to recover the second eigenvalue in the subfield. This contradicts hn. The conclusion that every stable subspace is zero or the whole plane over the algebraic closure is absolute irreducibility.

The dictionary between the manuscript and the explicit matrix statement is a mathematical correspondence audit. Lean checks the matrix formulation directly. No external theorem assumption, semisimplification hypothesis, or restriction on the characteristic is added.

## Replay evidence

Pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The two named results in `PaperIII/Audit_RevisedProof611.lean` each printed only propext, Classical.choice and Quot.sound in both replays at each proof revision.

- [Run 2](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51766274674), commit 1ee2421423a9dcfdbbf8026e5ef759c38d23e18c, jobs 160032861511 and 160032861544.
- [Run 6](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51830021711), commit a8c0002cdf935a63ab3fb902983a83a6cdf3cb41, jobs 160236441477 and 160236441323. Both 6.11 jobs passed. A separate 6.2 failure affected the workflow overall.
- [Track 01](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51830021688), same revision, jobs 160236496148 and 160236496134 also checked the trace recovery theorem.

The main proof and its audit were identical across these two proof revisions. This certificate covers only 6.11. The aggregate build is a separate integration check.
