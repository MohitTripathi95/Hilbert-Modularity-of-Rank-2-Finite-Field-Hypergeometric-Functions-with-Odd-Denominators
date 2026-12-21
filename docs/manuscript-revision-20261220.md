# Active manuscript revision — December 20, 2026

The author's revised file is `Hilbert_Modularity_Odd_Denominators_Numbered_Revised.tex`, dated November 1, 2026; revised December 20, 2026. Exact private source SHA-256: `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`. The complete source stays private. The archived November 1 SHA-256 `ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee` and its 82-entry statement register remain historical, not active targets.

## Inventory and certificate transfer

The revised source has 64 mathematical entries: 34 lemmas, 12 propositions, 9 theorems (including 4 introductory theorems), 7 corollaries (including 1 introductory corollary), and 2 definitions. Three numbered remarks are excluded from the inventory but counted in the section-based numbering. The inventory contains restatements and definitions; it is not a count of independent theorems. 43 revised entries match at least one old source label; the unlabelled Serre-type definition matches old ID 45 by content. Label match alone is not proof equivalence.

Seven legacy certificates apply to the revised source after direct statement and evidence comparison. They are marked **certified (carried forward)**, not new proofs or new independent CI runs:

| Revised number | Legacy ID | Status / evidence |
|---|---|---|
| 2.6 | 14 | Existing exact McCarthy/GPRV identity holds uniformly in the supplied character; revised explicit power-residue choice is a specialization. [Evidence](../docs/certificates/prop-McCarthy-normalization.md) |
| 2.7 | 9 | Identical mathematical statement (only title/format changed). [Evidence](../docs/certificates/lem-residualtraces.md) |
| 6.10 | 67 | Identical subgroup, unipotent, characteristic-polynomial, absolute irreducibility implication. [Evidence](../docs/certificates/lem-unipotent-frobenius.md) |
| 7.4 | 42 | Same term-by-term formula; revised t nonzero premise narrows source and omits redundant normalization clarification. [Evidence](../docs/certificates/lem-BCM-GPRV-normalization.md) |
| 7.8 | 45 | Same Serre-type predicate for actual continuous rank-two representations and complex conjugations; explanatory sentences removed. [Evidence](../PaperIII/Manuscript45SerreType.lean) |
| 7.9 | 46 | Identical finite-trace-field conjugacy implication. [Evidence](../docs/certificates/lem-finitefielddescent.md) |
| 8.2 | 59 | Identical abelian restriction and SL2 containment implication. [Evidence](../docs/certificates/lem-large-image-abelian.md) |

The revised initial count is 7/64 (5/34 lemmas, 1 proposition, 1 definition). Previous 22/82 remains the historical count; neither the 12 old certified entries absent as standalone revised entries nor the two broadened revised entries are discarded as Lean infrastructure. The affected old IDs 20, 33 and 34 remain historical certifications:
- Revised Lemma 6.2 (old 20) states stable-lattice comparison without a rank bound. The verified comparison is rank two. Establish arbitrary-rank lattice independence/Brauer–Nesbitt, or obtain author clarification; do not silently add a rank condition.
- Revised Lemma 2.10 (old 33 and 34) generalizes to any finite-dimensional semisimple representations and an elementary abelian 2-quotient, with irreducibility of V rather than its restriction. Reuse the verified cyclotomic field identification and generalize the descent using simultaneous eigenspaces on the restricted intertwiner space. The new statement is stronger; its written proof gives a route, not a completed Lean certificate.

## Existing mathematical infrastructure

The successful 1,446-declaration aggregate and independent replay (run 50560344116, proof checkpoint aa3907286fdb8d6c54b5a9ff370fb8c09b0b17a7) remain usable without renaming Lean identifiers. The external Chebotarev proof and prime-trace promotion have separately verified evidence. The staged 67 geometry and specialization declarations and additional external prime path remain candidates pending repairs and replays; do not add them to the aggregate based on staging. In the external port run 50560344112, three new ExternalQuadraticPrimeValues declarations passed the strict audit, while ExternalActualPrimePath failed. Do not report that entire run as successful.

| Old register ID | Revised anchor | Continue |
|---|---|---|
| 32 | Lemma 2.9 (lem:promotion) | Actual Hilbert eigenform attachment and compatible-system promotion |
| 22 | Lemma 6.3 (lem:lisse-specialization) | Actual lisse adic specialization and comparison |
| 48 | Lemma 7.11 (lem:fivefield) | Identical statement; trace field and descent, geometric quotient/RM components |
| 19 | Proposition 3.3 (prop:Euler-direct-congruence) | Actual geometric Frobenius and integral congruence |
| 37 | Lemma 7.1 (lem:edgebookkeeping) | Common-prime effective residual descent |
| 39 | Theorem 1.2 (thm:intro-pointwise) | Actual automorphic one-edge proof, cyclic base change |
| 40 | Theorem 7.2 (thm:generalden) | Conditional path induction, not unconditional all-odd modularity |

## Revised principal targets

- Theorem 1.1: unconditional Hecke identity, including inert-prime trace square and extension-field trace powers; depends on Corollary 4.7, determinant/oddness Theorem 2.11, actual GPRV trace realization, smooth proper base change and local-global compatibility.
- Corollary 4.7: unconditional modularity for all odd denominators and nonsingular rational parameters; distinct from conditional denominator-path Theorem 7.2. Verify MPVT inputs for Lemma 4.2, reflection/CM, mixed Euler comparison (3.1, 3.4–3.8), quarter-point Lemmas 4.3–4.5 and Proposition 4.6.
- Proposition 5.1: signed inert-prime quotient trace; reuse actual Euler/quotient geometry, roots/characters, Frobenius and trace-square declarations. Prove twisted Lefschetz and identify the signed sum.
- Theorems 1.2–1.4: one-edge lift, finite-etale invariant-line covers/thinness, exact exceptional sets and six-fibre denominator-15 result. Reuse generic residual representations, finite covers, terminal three/five, verified finite field and matrix components; verify newly stated prime/parameter tests and classification inputs.

Future work uses this revision as the sole statement source, consults the private exact file before certifying, and preserves the legacy certificates and audit evidence. Existing axiom policy and independent replays remain mandatory. No new Lean code or fresh compiler verification is asserted by this migration commit. No new mathematical error identified in the previously certified statements reviewed; the broader scope of 6.2 and 2.10 is a source-to-proof mismatch, not a confirmed manuscript error.
