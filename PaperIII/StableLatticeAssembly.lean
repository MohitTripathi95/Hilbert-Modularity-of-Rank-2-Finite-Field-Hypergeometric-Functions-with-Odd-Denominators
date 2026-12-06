import PaperIII.AssociatedGradedComparison
import PaperIII.IntegralLatticeComparison
/-! The common integral matrix model and arbitrary associated-graded
comparison are combined without assuming either reduction semisimple.
A basis of each stable lattice supplies the integral matrices; actual
local coefficient-ring construction remains a separate obligation. -/
namespace PaperIII.StableLatticeAssembly
open Matrix RankTwoSemisimplification
noncomputable section
variable {R L k G : Type*} [CommRing R] [Field L] [Field k] [Group G]

theorem stable_lattice_semisimplifications
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  have hp := IntegralLatticeComparison.common_lattice_reduction_charpoly inc hi red r s P hP h
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr hs
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r g).map red).trace = ((s g).map red).trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    change ((r g).map red).det = ((s g).map red).det
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using hh

theorem comparison_after_coefficient_enlargement {R' k' : Type*} [CommRing R'] [Field k']
    (inc : R →+* L) (hi : Function.Injective inc) (j : R →+* R') (red : R' →+* k')
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k')
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j) r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j) s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  stable_lattice_semisimplifications inc hi (red.comp j) r s P hP h rr ss hr hs

end
end PaperIII.StableLatticeAssembly
