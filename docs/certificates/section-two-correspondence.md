# Correspondence audits for Definition 2.1 and Lemmas 2.3 and 2.8

Private revised source SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

These are clause-by-clause audits. They separate the written arguments from the named Lean results. No external result is added as a Lean axiom. The three entries remain open for end-to-end verification.

## Definition 2.1 — lines 403–429

| Clause | Finding |
| --- | --- |
| Frobenius and reciprocity | The paper chooses geometric Frobenius for both sides. The associated finite character must take a local uniformizer to its value on geometric Frobenius. No comparison with an independently constructed reciprocity map has been formalized here. |
| Effective realization | The stated convention assigns −1 to the cyclotomic character and {0,1} to effective first cohomology. The two weights are consistent with dualizing a Tate realization of weights {0,−1}. The identification of the actual motive and its labelled de Rham filtration remains external. |
| Jacobi normalization | In the rational parameter convention a class is zero precisely when it is an integer. `Compatible24.jacobiPower` counts whether both classes are nonzero. `symmetric_jacobi` handles integral v. The complementary calculations are `jacobi_trivial_first` and `jacobi_nontrivial_pair`. For HD the lower pair is integral, giving 1. For two nonintegral classes the factor is q. This checks the case split. It does not construct the GPRV Jacobi character or prove its evaluation from the motive. |
| Duality and scalar extension | For a geometric Frobenius matrix M on V, the matrix on the dual W is the inverse transpose. Extending coefficients commutes with taking this dual in finite dimension by the dual basis. One must use the étale comparison identifying H¹ with the dual of the rational Tate module before applying this calculation. |

The finite-field normalization of 2.6 does not by itself certify 2.1. In particular the splitting field, sign of reciprocity and dual realization cannot be recovered from the numerical Jacobi power.

## Lemma 2.3 — lines 494–503

1. At a place above ℓ apply the local algebraicity theorem cited in the paper to a sufficiently small open unit subgroup. After extension to contain all embeddings the character there is the product of embedded units to the negative labelled weights. `Compatible24.zero_weights_on_units` gives the trivial character. Injectivity of scalar extension descends that equality. The passage from de Rham to this product is an external input.
2. At a place of residue characteristic s distinct from ℓ, compactness puts the image of local units inside coefficient units since the valuation has discrete torsion-free target. Intersect the open pro-s subgroup with the inverse image of an open pro-ℓ subgroup. Every finite continuous quotient of its compact image is both an s-group and an ℓ-group, hence trivial. Profinite separation then kills the image. `coprime_local_image` treats the finite group step, not profinite separation.
3. At the finitely many ramified places choose a principal unit subgroup inside each kernel. Include all real places in the modulus to allow signs. The global reciprocity theorem used in the manuscript supplies the projection onto the finite ray class quotient with kernel killed by the character. If the reciprocity convention is reversed, invert the Artin map throughout.
4. Given that projection, `ray_character_of_kernel` constructs the quotient character by choosing a lift of each class, proves independence of lifts, and bounds its order by the class number for this modulus. Its values are roots of unity and may be transported to complex values using a compatible embedding of the finite cyclotomic value field. Pullback to ideles gives the required finite Hecke character.

The outstanding Lean inputs are local algebraicity, the continuous local subgroup argument and global ray class reciprocity. The proof does not follow merely from finite ramification.

## Lemma 2.8 — lines 701–707

Fix a coefficient embedding for each λ. Finite order ensures that the character values lie in a common cyclotomic field. Global reciprocity supplies one finite Hecke character η with the normalization fixed just after Definition 2.1. Twist the automorphic representation by η composed with determinant. At a good prime with scalar c this multiplies the trace by c and the determinant by c². Thus the local polynomial changes from 1−aT+dT² to 1−caT+c²dT². A finite twist preserves cuspidality since its determinant character is trivial on the unipotent radical. Compatibility of the Galois attachment with this twist is required for every λ. The reverse implication uses η⁻¹ and `Advance29.untwist`.

For a residual automorphic witness take a stable lattice after adjoining the finite character values. Roots of unity are units. Tensoring by the corresponding rank-one lattice commutes with reduction, as expressed in `reduce_integral_twist`. A scalar of ℓ-power order reduces to one since X^(ℓ^a)−1=(X−1)^(ℓ^a) in characteristic ℓ. Equivalently use the finite Teichmüller lift of the residual character. Twisting is exact with inverse twist and takes simple factors to simple factors. It therefore commutes with semisimplification. `twist_intertwiner` verifies preservation of the intertwining equations on matrices.

This leaves global reciprocity, the automorphic twist and Galois attachment compatibility, and the residual automorphic witness and its lattice in Lean. An abstract twist-closed predicate would assume the key mathematical step and was not used.

## Evidence

The [first](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447273) and [second](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447304) Track 04 replays checked six names each. For the Track 03 changes see [the corrected run](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52039018930). Workflow success verifies only the listed Lean declarations.
