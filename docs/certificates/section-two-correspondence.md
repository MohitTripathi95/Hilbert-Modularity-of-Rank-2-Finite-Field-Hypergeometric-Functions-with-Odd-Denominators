# Correspondence audits for Definition 2.1 and Lemmas 2.3 and 2.8

Private revised source SHA-256 `deed86961f07927dd81adb7e6d15c2a4fae01edb6c8261cbd552c3fd56525b0f`.

These are clause-by-clause audits. They separate the written arguments from the named Lean results. No external result is added as a Lean axiom. The three entries remain open for end-to-end verification.

## January 1 verification of the revised manuscript

Both jobs for Track 05 in [run 187](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/53108454096) checked the same 57 declarations. In that run Tracks 03 and 04 failed. After the fixes, both jobs for each of those tracks in [run 188](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/53112398375) checked 59 and 33 declarations respectively. The changes in `528bf674` left Track 05 and its audit unchanged. Together the three tracks gained 13 declarations over the December 29 counts.

[Aggregate audit 477](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/53105459957) checked 1,848 declarations twice after the Track 06 repair. [Aggregate audit 481](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/53112398365) at `528bf674` checked 1,862 distinct names twice. The two logs agreed on every name and axiom list. The 14 additions are the 13 Section 2 declarations below and `quarter_auxiliary_lower_full_conductor_witness`. No declaration depended on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

A later [Track 06 run 191](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/53117166526) verified 69 declarations twice at `13913b29`. Its new cyclotomic enlargement lemma requires the scalar tower for the chosen algebra structure on the closure. It was added after audit 481. The three entries below remain open in the manuscript register.

### Definition 2.1

`fixed_pair_equiv_formula` computes the map from the first character space to the inversion-fixed part of the pair as \(x\mapsto x+Ax\). For the Euler scheme, `real_character_equivariant_descent` proves that this map intertwines the descended action with the ambient action. In particular the two descriptions agree as representations.

`descent_orbit_continuity` uses the open stabilizer of a cyclotomic generator and right translation. The resulting `cyclotomic_continuity_criterion` identifies continuity of the descended orbits with continuity at the identity of the ambient orbits of vectors in the chosen character space. The criterion applies to any chosen topology. It still requires the actual ℓ-adic topology and a proof of the ambient continuity condition. The dimension, GPRV identification, labelled weights, reciprocity convention and comparison with the dual Tate module remain open.

### Lemma 2.3

`adic_unit_control` and `open_kernel_away_adic` give the open-kernel argument for continuous maps between unit groups of adic local rings of different residue characteristics, with Hausdorff target. This eliminates the separate congruence-control and separation hypotheses in that argument.

`galois_descent` and `galois_descent_continuous` factor the continuous absolute Galois character through the topological abelianization. For a continuous dense reciprocity homomorphism, `galois_exponent_of_comparison` carries any exponent of the matching complex character back to the original Galois character. Under the local hypotheses of `hecke_of_exceptional_kernels`, `hecke_from_galois` proves finite order and produces the complex Hecke character with the comparison of values.

The reciprocity map and its local compatibility are still inputs. Applying these results to the manuscript requires identifying the local unit restrictions, including integral unit targets away from ℓ, proving the required compactness for the exceptional places, and deriving local algebraicity at ℓ from the de Rham hypothesis.

### Lemma 2.8

`continuous_residual_twist` starts with a continuous character into the units of a finite discrete residue field. Under the specified hypotheses on the coefficient ring and compact group representation it constructs a continuous finite-order characteristic-zero lift with exactly the same kernel, together with the common lattice model, reductions and semisimplifications.

`open_twist_kernel` and `compact_level_twist` intersect a compact level with the kernel of the determinant character. The new level is compact and relatively open in the original level. The twist remains nonzero and invariant there. The equivalence of Hecke relations concerns sums with representatives in one double coset at the refined level. It does not establish existence of a global cuspidal automorphic representation or its compatible Galois attachments. Reciprocity for the finite twist and identification of the prescribed residual witness also remain open.

## December 29 verification of the revised manuscript

[Run 128](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52650336822) at commit `402d906` checked the same names in two independent jobs for each track. Track 03 checked 53, Track 04 checked 30 and Track 05 checked 53. Of these, 22 were added to the three tracks since the 1,796-declaration audit. A successful replay checks the named Lean statements. For each manuscript entry we list the hypotheses which still prevent certification.

### Definition 2.1, lines 403–429

`descend_swapped_action` uses the injection \(x\mapsto x+Ax\) from the first of two disjoint subspaces interchanged by an involution \(A\). If an element of the group sends \(x\) to the other subspace, the descended action applies \(A\) after that element. Injectivity proves the group law. `real_character_descent` instantiates this construction on the Euler scheme. For a faithful label, `deck_label_fixed_iff` detects the stabilizer by its action on a primitive root. Thus `cyclotomic_character_descent` gives coefficient transport on the stabilizer and transport followed by inversion on the other coset.

The resulting representation acts on a single character space. Its dimension, continuity and identification with the effective realization still need proofs. The labelled Hodge–Tate comparison, reciprocity normalization and comparison with the dual of the Tate module also remain open.

### Lemma 2.3, lines 494–503

`unit_part` splits an idele of trivial divisor into a product of finite integral units and a purely archimedean idele. `product_kernel` proves the required approximation using finite truncations in the product topology. `infinite_idele_square` joins the square of the latter idele to 1 by varying all real coordinates simultaneously. The character into the totally disconnected target is constant along this path. If \(m\) is a common exponent at the exceptional finite places, the resulting exponent bound is \(2m\,\#\mathrm{Cl}(F)\).

`hecke_of_exceptional_kernels` constructs a continuous finite-order complex Hecke character from a continuous idèle class character, triviality on unramified local units, compactness of the exceptional unit groups and openness of their kernels. It removes the previous approximation hypothesis. To start with the Galois character in the lemma, global and local reciprocity and their compatibility must still be instantiated. The local unit hypotheses require local algebraicity from the de Rham condition at places above ℓ and the local kernel argument away from ℓ.

### Lemma 2.8, lines 701–707

`compact_orbit_lattice` uses compactness to cover the group by finitely many translates modulo an open basis span. This proves finite generation of the span of all basis orbits, which is stable by the group law. `standard_span_open` proves the openness hypothesis from openness of the coefficient integers. `twist_over_open_integers` constructs the integral matrices, the reduction, a semisimplification and a common integral model of a finite twist for a compact group acting continuously on each vector, over the specified principal ideal domain and fraction field.

The theorem removes the need to supply integral matrices in advance. An actual cuspidal automorphic witness, Hecke character via reciprocity, its compatible Galois attachments at every coefficient place and the identification of the prescribed residual witness still have to be constructed.

## Earlier follow-up verification for the revised manuscript

### Definition 2.1

The two Track 06 replays in [run 85](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52219943421) verified `actualEulerInversionGaloisEquivariant`. The inversion is defined on the localized Euler ring, reverses the deck action, and commutes with coefficient automorphisms. [Run 87](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52228063196) verified the Track 05 application to the open scheme and its first cohomology.

For a faithful character $\chi$ of order $N>2$, the $\chi$ and $\chi^{-1}$ subspaces are disjoint. The map $v\mapsto v+Av$, where $A$ is the inversion operator, identifies the first subspace with the fixed part of their sum. The real cyclotomic Galois group preserves this fixed part. `cyclotomic_euler_representation` constructs its action for an embedding of the full cyclotomic field into the coefficient field.

The equivalence preserves the dimension of the chosen summand. Proving that this dimension is two, comparing this open cohomology construction with the effective GPRV realization, and establishing continuity, the labelled Hodge–Tate weights and the normalization comparisons remain separate obligations.

### Lemma 2.3

[Run 80](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52203232077) checked the quotient map and [run 81](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52203492146) checked the construction below twice on Track 03. Both Track 05 jobs in run 81 stopped in the earlier Track 06 dependency. Each Track 03 replay in run 81 passed 39 declarations, including 11 added after run 70.

For an idele $x$, the exponent at a finite place is the negative of the additive exponent of its multiplicative valuation. With this convention a uniformizer has exponent one. The product of prime ideals with these exponents is finite because the components have valuation one almost everywhere. `idele_divisor_principal` computes the image of a principal idele. `idele_divisor_kernel` identifies the kernel with ideles having valuation one at every finite place. `class_map_of_divisor` descends the map to the ordinary ideal class group of the ring of integers. The proof uses the finiteness of that group.

The conclusion of `hecke_of_local_approximation` includes an actual continuous finite-order complex character, with its values matched through an embedding of the algebraic coefficient subfield. The input still includes a continuous pullback along reciprocity, local approximation for the kernel, and suitable unramified and compact local subgroups with open kernels. To certify the manuscript, instantiate these data using actual local and global reciprocity and prove local algebraicity at the places above ℓ from the de Rham hypothesis.

### Lemma 2.8

The two Track 04 replays in [run 78](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52201946676) and [run 81](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52203492146) checked the integral and residual constructions. Each final Track 04 replay passed 26 declarations, including seven added after run 70.

`finite_twist_lattice` lifts finite-order scalars to units in an integrally closed coefficient ring and constructs a single twisted integral matrix representation. Its scalar extension and reduction give the prescribed twists. In the opposite direction, `residual_twist_via_teichmuller` uses the multiplicative Teichmüller section over a complete coefficient ring with perfect residue field. The construction is compatible with semisimplification, including reducible reductions.

These results start from an integral matrix model. A full certificate still requires the actual automorphic realization and attachments over the coefficient places, reciprocity compatibility and the integral model of the residual automorphic witness.

## Earlier December 27 verification update

[Run 69](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52156333822) and [run 70](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52157403699) each passed two replays per track. Run 70 checked 28 names in Track 03, 19 in Track 04 and 38 in Track 05 on each replay. The two runs overlap. Together they add 22 distinct declarations to the earlier 1,709-name baseline. The counts below describe supporting results. All three manuscript entries remain open.

### Definition 2.1

Track 05 adds 11 declarations. The split action uses a faithful character constructed by descending the geometric deck roots to a field with a primitive root. Over the real cyclotomic field, `real_deck_orbit` proves that a coefficient automorphism either fixes the label or takes it to its inverse. For a vector in the original character space, `real_euler_action` places its image in the sum of those two spaces in the cohomology of the branch-free scheme. This does not identify a rank-two descent. A proof still needs to compare the relevant summand with the effective GPRV realization, establish its labelled Hodge–Tate weights, and match the geometric Frobenius, Jacobi and reciprocity conventions.

### Lemma 2.3

Track 03 adds six declarations. `open_kernel_of_local_formula` starts with a local algebraicity formula on an open subgroup. `open_kernel_away` uses separation and continuity for the maximal ideal filtrations, and `real_place_square` treats the real sign. Given a finite class quotient whose kernel lies in the closure of the group generated by the specified local subgroups, `local_to_global_exponent` gives a common exponent. `hecke_of_local_units` constructs a continuous finite-order complex character from this data. It remains to derive the local formula from the de Rham hypothesis and supply the actual reciprocity map, local unit images and class quotient with the required generation and topology properties.

### Lemma 2.8

Track 04 adds five declarations. `finite_hecke_pullback` uses a supplied continuous reciprocity homomorphism. `twist_double_coset_iff` proves the two directions of the eigenvalue transformation on a double coset with trivial determinant character on the level subgroup. `compare_hecke_twist` identifies the two semisimple representations from the Hecke equations, both local attachments, the character comparison and density in characteristic different from two. One still needs to construct the global automorphic witnesses, prove their local attachments at every coefficient place and realize the residual twist on a stable lattice. The matrix reduction and semisimplification calculations alone do not supply those witnesses.

## Earlier correspondence review

### Definition 2.1 — lines 403–429

| Clause | Finding |
| --- | --- |
| Frobenius and reciprocity | The paper chooses geometric Frobenius for both sides. The associated finite character must take a local uniformizer to its value on geometric Frobenius. No comparison with an independently constructed reciprocity map has been formalized here. |
| Effective realization | The stated convention assigns −1 to the cyclotomic character and {0,1} to effective first cohomology. The two weights are consistent with dualizing a Tate realization of weights {0,−1}. The identification of the actual motive and its labelled de Rham filtration remains external. |
| Jacobi normalization | In the rational parameter convention a class is zero precisely when it is an integer. `Compatible24.jacobiPower` counts whether both classes are nonzero. `symmetric_jacobi` handles integral v. The complementary calculations are `jacobi_trivial_first` and `jacobi_nontrivial_pair`. For HD the lower pair is integral, giving 1. For two nonintegral classes the factor is q. This checks the case split. It does not construct the GPRV Jacobi character or prove its evaluation from the motive. |
| Duality and scalar extension | For a geometric Frobenius matrix M on V, the matrix on the dual W is the inverse transpose. Extending coefficients commutes with taking this dual in finite dimension by the dual basis. One must use the étale comparison identifying H¹ with the dual of the rational Tate module before applying this calculation. |

The finite-field normalization of 2.6 does not by itself certify 2.1. In particular the splitting field, sign of reciprocity and dual realization cannot be recovered from the numerical Jacobi power.

### Lemma 2.3 — lines 494–503

1. At a place above ℓ apply the local algebraicity theorem cited in the paper to a sufficiently small open unit subgroup. After extension to contain all embeddings the character there is the product of embedded units to the negative labelled weights. `Compatible24.zero_weights_on_units` gives the trivial character. Injectivity of scalar extension descends that equality. The passage from de Rham to this product is an external input.
2. At a place of residue characteristic s distinct from ℓ, compactness puts the image of local units inside coefficient units since the valuation has discrete torsion-free target. Intersect the open pro-s subgroup with the inverse image of an open pro-ℓ subgroup. Every finite continuous quotient of its compact image is both an s-group and an ℓ-group, hence trivial. Profinite separation then kills the image. `coprime_local_image` treats the finite group step, not profinite separation.
3. At the finitely many ramified places choose a principal unit subgroup inside each kernel. Include all real places in the modulus to allow signs. The global reciprocity theorem used in the manuscript supplies the projection onto the finite ray class quotient with kernel killed by the character. If the reciprocity convention is reversed, invert the Artin map throughout.
4. Given that projection, `ray_character_of_kernel` constructs the quotient character by choosing a lift of each class, proves independence of lifts, and bounds its order by the class number for this modulus. Its values are roots of unity and may be transported to complex values using a compatible embedding of the finite cyclotomic value field. Pullback to ideles gives the required finite Hecke character.

The outstanding Lean inputs are local algebraicity, the continuous local subgroup argument and global ray class reciprocity. The proof does not follow merely from finite ramification.

### Lemma 2.8 — lines 701–707

Fix a coefficient embedding for each λ. Finite order ensures that the character values lie in a common cyclotomic field. Global reciprocity supplies one finite Hecke character η with the normalization fixed just after Definition 2.1. Twist the automorphic representation by η composed with determinant. At a good prime with scalar c this multiplies the trace by c and the determinant by c². Thus the local polynomial changes from 1−aT+dT² to 1−caT+c²dT². A finite twist preserves cuspidality since its determinant character is trivial on the unipotent radical. Compatibility of the Galois attachment with this twist is required for every λ. The reverse implication uses η⁻¹ and `Advance29.untwist`.

For a residual automorphic witness take a stable lattice after adjoining the finite character values. Roots of unity are units. Tensoring by the corresponding rank-one lattice commutes with reduction, as expressed in `reduce_integral_twist`. A scalar of ℓ-power order reduces to one since X^(ℓ^a)−1=(X−1)^(ℓ^a) in characteristic ℓ. Equivalently use the finite Teichmüller lift of the residual character. Twisting is exact with inverse twist and takes simple factors to simple factors. It therefore commutes with semisimplification. `twist_intertwiner` verifies preservation of the intertwining equations on matrices.

This leaves global reciprocity, the automorphic twist and Galois attachment compatibility, and the residual automorphic witness and its lattice in Lean. An abstract twist-closed predicate would assume the key mathematical step and was not used.

### Earlier evidence

The [first](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447273) and [second](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52037216861/job/160897447304) Track 04 replays checked six names each. For the Track 03 changes see [the corrected run](https://github.com/MohitTripathi95/Hilbert-Modularity-of-Rank-2-Finite-Field-Hypergeometric-Functions-with-Odd-Denominators/actions/runs/52039018930). Workflow success verifies only the listed Lean declarations.
