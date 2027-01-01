# Certification: lem:oddness-edge

Register ID 38. Original LaTeX (1 November 2026), lines 1982–2023, SHA-256 ecee68996255484d7fb65b89b7dc3dbc55193e22020e6269f089e03e804f51ee. Source reopened directly and hash checked before this review; unpublished source not republished.

Proof commit fa832881e1c93d16b8ed5df25024dedfe5fb2ade. GitHub Actions run 47632365465: all 42 component lanes and integrated build (146029321159) and independent replay (146030473307) succeeded, 44/44 jobs. Both complete builds: 8977 jobs, 274 unique audited declarations. Pinned Lean/Mathlib v4.34.0. Both complete audits of every listed declaration contain only the permitted axioms propext, Classical.choice, Quot.sound (or a subset); no sorryAx or unapproved axioms.

- `PaperIII.RankTwoSemisimplification.proper_subrep_dims`
- `PaperIII.RankTwoSemisimplification.graded_det`
- `PaperIII.RankTwoSemisimplification.semisimplification_det`
- `PaperIII.FinalOddness.actual_semisimplification_det`
- `PaperIII.FinalOddness.oddness_along_actual_semisimplifications`
- `PaperIII.FinalOddness.oddness_transfer_residual_determinants`
- `PaperIII.PriorityOddness.involution_scalar_character`
- `PaperIII.LemmaOddness.odd_sign_lifts`

## Manuscript correspondence

1. In the manuscript choose stable integral lattices for the two rank-two representations over E_lambda. Their bases give integral matrix homomorphisms rs, rt over the ring of integers R; inc is its injective coefficient inclusion and red is reduction into the common residual coefficient field (or its algebraic closure). A lattice basis and the originally chosen coefficient-space basis differ by an invertible matrix Ps or Pt, precisely the verified change-of-basis hypotheses hrs and hrt. These are coordinate expressions of the stated stable-lattice hypothesis, not additional arithmetic hypotheses.
2. The actual associated graded is used for each reduction. In rank two the simple case is a single irreducible constituent; otherwise a nonzero proper invariant subspace and its quotient both have dimension one by proper_subrep_dims. IsSemisimplification is exactly these possibilities, up to an equivariant linear isomorphism. graded_det applies Mathlib's determinant formula for an invariant submodule and its actual quotient; semisimplification_det uses the product action and invariance under an intertwining equivalence. actual_semisimplification_det transports this result to matrix representations. The final theorem does not assume determinant preservation.
3. The manuscript's isomorphism of semisimplifications with a scalar twist, written in chosen residual bases, gives hiso with one invertible conjugating matrix P for all group elements. The determinant of a rank-two scalar multiple contributes the square of the character. oddness_along_actual_semisimplifications derives the required residual determinant equality and invokes oddness_transfer_residual_determinants. This proof uses arbitrary scalar residual characters, not merely quadratic ones. At every c in the chosen set C of involutions, involution_scalar_character proves chi(c)^2=1 from c*c=1. Total oddness of the target is ht, and odd_sign_lifts forces the source integral determinant to be -1 since the two signs have distinct reductions in odd characteristic. Finally the proof carries the integral determinant back to the original coefficient field and original basis.
4. Specialize G to G_L and C to the collection of complex conjugations at all real places. Each is an involution. The theorem holds for every member of C, so yields total oddness as stated. For the edge clause the residual comparison on G_L in Lemma 37 is the hypothesis of this implication. The verified result applies to either the trivial or quadratic edge character. It neither claims nor needs a proof of the antecedent in Lemma 37 as part of this lemma.

Scope: certification of the conditional oddness-transfer lemma with the source's stable lattice and residual-isomorphism hypotheses. The usual number-field, local coefficient-ring, complex-conjugation and compatible-basis specializations are mathematical correspondence steps; they are not all packaged in one native Lean Galois theorem. The arithmetic construction and congruence of the actual effective representations in Lemma 37 are separate and remain uncertified. No CM-only congruence is used to evaluate a complex conjugation.

Certification is restricted to this manuscript lemma under the project's algebraic statement correspondence convention. No surrounding statement is certified by this entry.
