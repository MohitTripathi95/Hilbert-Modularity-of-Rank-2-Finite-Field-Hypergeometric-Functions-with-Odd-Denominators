# Hilbert Modularity of Finite-Field Hypergeometric Functions with Odd Denominators

Lean 4 formalization of the research manuscript by Mohit Tripathi, Department of Mathematics and Statistics, Texas Tech University.

**Development status (December 20, 2026 revision):** 7 of 64 mathematical entries are covered by carried-forward certificates (5 of 34 lemmas, 1 proposition and 1 definition). Two additional revised entries have narrower legacy certificates that need generalization. The [active revised statement register](docs/statement-register-revised-20261220.csv) and [migration audit](docs/manuscript-revision-20261220.md) define the current manuscript targets. The [November 1 register](docs/statement-register.csv), with 22/82 historical certificates, is preserved unchanged. The full manuscript is not included in this repository.

## Reproduce the build

Install Git, VS Code and the Lean 4 extension (with elan). Clone this repository and open its root folder in VS Code:

```sh
git clone https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators.git
cd Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators
lake exe cache get
lake build
lake env lean PaperIII/Audit.lean
```

Open `PaperIII/Arithmetic.lean` to inspect the declarations and Lean Infoview. Lean and Mathlib are pinned to v4.36.0, with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and transitive dependencies locked in `lake-manifest.json`. The latest successful aggregate audit covers 1,446 declarations (run 50560344116); it is not a full manuscript certificate.

## Mathematical correspondence

The [revised statement register](docs/statement-register-revised-20261220.csv) records the 64 mathematical environments in the December 20 revision (three numbered remarks are excluded, but their numbering is preserved). Introductory restatements and definitions are inventory entries, not independent theorems. Legacy Lean identifiers remain stable; use source labels and the crosswalk rather than legacy register IDs as theorem numbers. The November 1 register and correspondence documents remain historical evidence. The [verification policy](docs/verification.md) distinguishes elementary proof components, conditional results and full manuscript certification.

The [active statement](docs/active-statement.md) records the original Euler-congruence obligation and the later parallel campaign.

The first arithmetic components concern complete-block parameter transport, the residual trace obstruction, the rank-two Frobenius trace identity and the level-three discriminant simplification. The Euler module records the finite-sum step of termwise integral congruence; it does not yet establish character reduction, GPRV normalization or the Galois comparison.

## Verification

GitHub Actions builds the library and audits each listed proof for transitive axioms. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted. A green build verifies the included declarations, not the whole manuscript.

The manuscript's original source is not included in this public repository. No license or publication status is inferred from this development repository.
