import PaperIII.RankTwoBrauerNesbitt
import PaperIII.IntegralLatticeComparison
import PaperIII.ResidualTraceCampaign
import PaperIII.CompatiblePromotion
import PaperIII.EdgeBookkeeping
import PaperIII.ActualEuler

/-! Parallel integration obligations for 9, 20, 32 and 37.
The Frobenius trace and coverage hypotheses are explicit arithmetic
inputs and remain open for the actual manuscript Galois groups. -/
namespace PaperIII.ComparisonIntegration
open Matrix
noncomputable section
variable {k G : Type*} [Field k] [Group G]

theorem matrix_character (r : G →* Matrix (Fin 2) (Fin 2) k) (g : G) :
    (FinalOddness.matrixRep r).character g = (r g).trace := by
  exact Matrix.trace_toLin'_eq _

theorem rank_two_matrix_charpoly_iso
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h : ∀ g, (r g).charpoly = (s g).charpoly) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply RankTwoBrauerNesbitt.rank_two_semisimple_iso
  · simp
  · simp
  · intro g
    rw [matrix_character,matrix_character,Matrix.trace_eq_neg_charpoly_nextCoeff,
      Matrix.trace_eq_neg_charpoly_nextCoeff,h g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have hc := congrArg (fun p : Polynomial k => p.coeff 0) (h g)
    simpa [Matrix.charpoly_fin_two] using hc

theorem residual_semisimple_frobenius_iso
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G) (h2 : (2:k) ≠ 0)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      r g = r (h*f*h⁻¹) ∧ s g = s (h*f*h⁻¹))
    (ht : ∀ f ∈ S, (r f).trace = (s f).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :=
  rank_two_matrix_charpoly_iso r s
    (residual_charpoly_of_frobenius_coverage r s S h2 hcover ht)

theorem integral_semisimple_reduction_iso {R L : Type*} [CommRing R] [Field L]
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹)
    [Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))]
    [Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))] :
    Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))) :=
  rank_two_matrix_charpoly_iso _ _
    (IntegralLatticeComparison.common_lattice_reduction_charpoly inc hi red r s P hP h)

/-- Common coefficient-polynomial promotion and comparison in rank two.
Full joint coverage at a coefficient place is not asserted to follow
from finite-image coverage; the arithmetic density/continuity step
must supply equality on the full group. -/
theorem promote_rank_two_from_full_trace {E I : Type*} [Field E]
    {K : I → Type*} [∀ i, Field (K i)]
    (iota : ∀ i, E →+* K i)
    (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (K i))
    (S : Set G) (P Q : G → Polynomial E) (i₀ : I)
    (hr : CompatiblePromotion.CompatiblePolynomials iota r S P)
    (hs : CompatiblePromotion.CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly)
    (hfull : ∀ i, (∀ g ∈ S, (r i g).charpoly = (s i g).charpoly) →
      ∀ g, (r i g).charpoly = (s i g).charpoly)
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) := by
  intro i
  exact rank_two_matrix_charpoly_iso _ _ (hfull i
    (CompatiblePromotion.promote_frobenius_polynomials iota r s S P Q i₀ hr hs h₀ i))

end
end PaperIII.ComparisonIntegration
