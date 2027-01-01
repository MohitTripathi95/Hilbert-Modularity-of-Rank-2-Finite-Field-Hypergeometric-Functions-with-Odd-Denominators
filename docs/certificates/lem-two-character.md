# Revised Lemma 3.1 — lem:two-character

Private numbered manuscript, lines 950–964, SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

## Correspondence

Use the namespace `PaperIII.Mixed31`. Take F to be the finite field in the statement and K a characteristic-zero cyclotomic field containing the values of all multiplicative characters and the nontrivial additive character used in the Gauss sums. This supplies the roots of unity of exponent exp(Fˣ). The nontrivial additive character is primitive since multiplication by any nonzero field element is bijective. Use the odd orders of the characters as the exponents, allowing order one.

* `mixedEuler` multiplies the normalized Gauss sum by q exactly when both characters are nontrivial. The denominator in the manuscript reverses the last two factors, which commute. The proof needs only A ≠ C, implied by the stated hypotheses.
* `mixedEuler_jacobi` uses reflection and the two nontrivial products, retaining every Fourier index. `pair_expansion` and `pair_orthogonality` give the equation txy = (1−x)(1−y). With x and 1−x nonzero, the equation rules out y = 0 and y = 1 since t ≠ 0. The factor q−1 cancels against 1−q with a minus sign.
* `mixedEuler_open` uses `jacobi_character_sum` to obtain exactly the two rational arguments in the manuscript. The subtype requires u ≠ 0, 1−u ≠ 0 and 1−tu ≠ 0. Since t ≠ 0 the third condition is u ≠ t⁻¹. At t = 1 the repeated restriction removes only one point.
* `mixedEuler_inversion` interchanges the two characters and inverts the parameter by the bijection χ ↦ χ⁻¹.
* `mixedEuler_congruence` supplies integral representatives of both field values and equality of their reductions. It allows distinct odd orders and distinct prime powers for the two ratios, including exponent zero.

## Written specialization to a prime above ℓ

Let E be the common cyclotomic field of the four multiplicative characters. Take R = O(E) and embed it into K, enlarging K to contain E. The zero-extended characters take values in R since every nonzero value is a root of unity, hence integral with integral inverse. Multiplicativity, the odd power identities and the two ratio identities hold in R by injectivity. For each prime L above ℓ take k = R/L and red the quotient map. This field has characteristic ℓ and the kernel is L. Thus the equality of reductions furnished by the Lean theorem is precisely the asserted congruence in R. The proof never reduces a Fourier denominator. The choice of number field, integral lifts and residue map in this paragraph is a written specialization.

## Verification evidence

At commit `92a2cab1e1ca484791c641f8dfffa2ffe62156f5`, both independent Track 05 checks in [run 21](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51935188274) passed. [Replay 1](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51935188274/job/160573114878) and [replay 2](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51935188274/job/160573115129) each checked all 21 names from `PaperIII/Audit_Track05.lean`. Every reported axiom list contained only `propext`, `Classical.choice` and `Quot.sound`. The register uses the written specialization above in addition to the Lean proofs.
