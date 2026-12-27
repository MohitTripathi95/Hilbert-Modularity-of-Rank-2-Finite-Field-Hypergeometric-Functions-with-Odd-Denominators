# Lemma 6.1 — Admissible triple

Private revised source SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

Statement lines 1886–1895. The preceding monodromy calculation starts in the subsection at line 1849. This is a manuscript correspondence with a written analytic specialization. The analytic continuation of solutions is not formalized in Lean.

## From the equation to the local operators

Work over ℂ. Let a=m/N for N≥3 and gcd(m,N)=1. In the usual range 0<m<N the equation has hypergeometric parameters (a,1−a;1,1). In the notation θ=t d/dt its operator is θ²−t(θ+a)(θ+1−a), which upon division by t gives the equation in the manuscript. The two upper exponentials are z and z⁻¹, where z=exp(2πim/N), while both lower exponentials are 1. The upper parameters are disjoint from the lower ones and z≠z⁻¹ since z has order N. Replacing m by another representative modulo N does not change the exponential data.

At zero, the series with constant coefficient 1 has successive coefficient ratio (n+a)(n+1−a)/(n+1)² and converges locally. At one use the reflected series. For either local solution y, the second solution is obtained by multiplying y by a primitive of 1/(t(1−t)y²). Its residue at the puncture is +1 at zero and −1 at one. A positive loop therefore adds a nonzero multiple of y to the second solution. Thus each local operator T satisfies (T−I)²=0 and T≠I. At infinity the indicial polynomial in the parameter 1/t is (s−a)(s−(1−a)). The difference is not integral since N does not divide 2m. Frobenius solutions give an ordered eigenbasis with multipliers z,z⁻¹. Choose based loops with product in order 0,1,∞ equal to one.

These are precisely the square-zero, nonidentity, product, and eigenbasis inputs of `PaperIII.Triple61.normal_form_of_infinity_eigenbasis`, using the primitive Nth root exp(2πi/N). That proof derives the absence of a common fixed vector and the trace at infinity. It produces one basis for the entire triple. This identifies the geometric local classes. No identification of an arithmetic Galois representation up to a constant twist is inferred.

## Independent companion calculation and loop order

[Beukers and Heckman, Proposition 3.2 and Theorem 3.5](https://math.uchicago.edu/~drinfeld/Hypergeometric_motives/Beukers-Heckman.pdf) identify the differential equation with the companion model for the exponential data above. Write τ=z+z⁻¹. The polynomials are X²−τX+1 and (X−1)². Their companions A and B have columns (0,1) and (−1,τ) or (−1,2), respectively. The source uses A, A⁻¹B, B⁻¹ in product order ∞,1,0. To use the manuscript product order set T₀=B⁻¹, T₁=A(A⁻¹B)A⁻¹=BA⁻¹, T∞=A. This changes the based loop at one by conjugation and preserves its local class. The product is now I. With P having columns (1,−1) and (0,1), det P=1 and TⱼP=PUⱼ for every j. This explicit conjugation works over the integral trace ring.

## Arithmetic labels and admissibility

`Manuscript15IntegralTriple.integral_real_triple` checks the three integral determinants and the product. `real_trace_admissible` and `Triple61.labelled_triple_order` give the semisimple-part, irreducibility, product, embedding and order statements. These match [Darmon, Definition 2.3](https://www.math.mcgill.ca/darmon/pub/Articles/Research/25.Modularity-fibres/paper.pdf). For absolute irreducibility, over any characteristic-zero extension the first two nonidentity unipotents have distinct unique fixed lines since τ≠2. The labelled embedding is injective and commutes with multiplication, so the order of the mapped infinity operator equals its original order. Its trace generates the real cyclotomic field because the mth power automorphism sends the standard generator to τ. The chosen complex embedding matches the primitive root label, and any other choice permutes the coprime labels.

## Evidence

[Track 02 replay 1](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51983067922/job/160723842260) and [replay 2](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51983067922/job/160723842276) each checked 26 declarations, including the labelled order and eigenbasis theorems. The written application above uses those results independently of the new companion calculation.

The companion check is also verified. [First replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447276) and [second replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447298) at cf20a3db each checked 28 names on Track 02, including `Triple61.levelt_conjugacy`, `Triple61.labelled_levelt`, `Triple61.labelled_triple_order` and the normal form. Each of those four uses only propext, Classical.choice and Quot.sound. [Independent aggregate replay](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/51983067880/job/160735424766) covers the integral triple, trace embedding and admissibility. All names here are in PaperIII.
