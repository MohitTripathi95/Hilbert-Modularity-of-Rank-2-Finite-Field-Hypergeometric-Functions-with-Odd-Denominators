import PaperIII.PairwisePromotionFromIso

/-! Construct the common algebraic rank-two Frobenius polynomials for
the actual coefficient embeddings of a common algebraic character.
This verifies the compatibility input to promotion, once the actual
automorphic system has been attached. It does not construct the
Hilbert eigenform or its Galois representations. -/
namespace PaperIII.AlgebraicTwistPromotion
open Polynomial
noncomputable section
variable {G E I : Type*} [Group G] [Field E]
  {C : I → Type*} [∀ i, Field (C i)]

def twistedPolynomial (a T D : E) : E[X] :=
  X^2 - Polynomial.C (a*T)*X + Polynomial.C (a^2*D)

theorem twisted_polynomial_map {F : Type*} [Field F] (i : E →+* F) (a T D : E) :
    (twistedPolynomial a T D).map i =
      twistedPolynomial (i a) (i T) (i D) := by
  simp [twistedPolynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]

theorem compatible_algebraic_twist
    (iota : ∀ i, E →+* C i)
    (r : ∀ i, G →* Matrix (Fin 2) (Fin 2) (C i))
    (chi : ∀ i, G →* (C i)ˣ) (eta : G →* Eˣ)
    (S : Set G) (T D : G → E)
    (hchi : ∀ i g, (chi i g : C i) = iota i (eta g : E))
    (hT : ∀ i g, g ∈ S → (r i g).trace = iota i (T g))
    (hD : ∀ i g, g ∈ S → (r i g).det = iota i (D g)) :
    CompatiblePromotion.CompatiblePolynomials iota
      (fun i => TrackCTwists.twist (chi i) (r i)) S
      (fun g => twistedPolynomial (eta g : E) (T g) (D g)) := by
  intro i g hg
  rw [Matrix.charpoly_fin_two, TrackCTwists.twist_det, TrackCTwists.twist_trace,
    twisted_polynomial_map, hchi i g, hT i g hg, hD i g hg] <;> rfl

end
end PaperIII.AlgebraicTwistPromotion
