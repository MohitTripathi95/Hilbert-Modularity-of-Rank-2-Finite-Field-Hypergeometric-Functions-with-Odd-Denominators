# Hilbert Modularity of Rank-2 Finite-Field Hypergeometric Functions with Odd Denominators

Lean 4 formalization of the research manuscript by Mohit Tripathi, Department of Mathematics and Statistics, Texas Tech University.

**Development status:** 22 of 82 manuscript entries are certified (13 of 31 lemmas, 7 of 21 propositions and 2 definitions); full manuscript certification is not yet achieved. See the [statement register](docs/statement-register.csv), the [Lemma 20 certificate](docs/certificates/lem-integralcomparison.md), and the independent replay certificates for [Proposition 66](docs/certificates/prop-matrix-certificate.md) and [Proposition 78](docs/certificates/prop-restored-blocks.md). The original LaTeX is retained separately; the public repository contains formalization materials, not the unpublished manuscript.

## Reproduce the build

Install Git, VS Code and the Lean 4 extension (with elan). Clone this repository and open its root folder in VS Code:

```sh
git clone https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators.git
cd Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators
lake exe cache get
lake build
lake env lean PaperIII/Audit.lean
```

Open `PaperIII/Arithmetic.lean` to inspect the declarations and Lean Infoview. Lean and Mathlib are pinned to matching v4.34.0 releases, with Mathlib at commit `5ed2965256430c3649e86755f9576b54eca72435` and all transitive dependencies locked in `lake-manifest.json`. The dependency baseline matches the author's supplied prime-denominator Lean archive. The migrated build and independent replay passed at proof commit 83f71cc (run 47586093937).

## Mathematical correspondence

The [statement register](docs/statement-register.csv) lists 82 source environments, including introductory restatements and examples. It records the source labels and line numbers in the supplied November 1, 2026 manuscript. These are inventory entries, not 82 independent theorems. The [verification policy](docs/verification.md) distinguishes elementary proof components, conditional results and full manuscript certification.

The [active statement](docs/active-statement.md) records the original Euler-congruence obligation and the later parallel campaign.

The first arithmetic components concern complete-block parameter transport, the residual trace obstruction, the rank-two Frobenius trace identity and the level-three discriminant simplification. The Euler module records the finite-sum step of termwise integral congruence; it does not yet establish character reduction, GPRV normalization or the Galois comparison.

## Verification

GitHub Actions builds the library and audits each listed proof for transitive axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted. A green build verifies the included declarations, not the whole manuscript.

The manuscript's original source is not included in this public repository. No license or publication status is inferred from this development repository.
