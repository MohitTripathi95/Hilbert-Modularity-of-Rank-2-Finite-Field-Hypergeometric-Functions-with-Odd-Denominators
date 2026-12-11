import PaperIII.Manuscript20LatticeCompletion

/-! Close the arbitrary-lattice and further coefficient reduction
obligations of Lemma 20. The input equivalence is of the original
field-linear representations, not an extra equivalence of matrices.
Use the existing basis theorem and rank-two Brauer--Nesbitt theorem. -/
namespace PaperIII.Manuscript20FinalComparison
open Matrix StableLatticeAssembly RankTwoSemisimplification
open Manuscript20LatticeCompletion
noncomputable section

section Coordinates
variable {R E G : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E] [Module.IsTorsionFree R E] [Group G]
  (r : Representation E G (Fin 2 → E))
  (M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
  [Submodule.IsSpanningLattice E M.toSubmodule]

/-- The original action in the extended integral basis. -/
def latticeCoordinates :
    Representation.Equiv
      (FinalOddness.matrixRep
        (integralScalarExtension (algebraMap R E) (stableIntegralMatrix r M))) r := by
  let c := rationalBasis M.toSubmodule
  refine Representation.Equiv.mk c.equivFun.symm ?_
  intro g
  apply LinearMap.ext
  intro x
  apply c.equivFun.injective
  change c.equivFun (c.equivFun.symm
      (((stableIntegralMatrix r M g).map (algebraMap R E)).toLin' x)) =
      c.equivFun (r g (c.equivFun.symm x))
  rw [LinearEquiv.apply_symm_apply,stableIntegralMatrix_realizes,Matrix.toLin'_apply]
  have h := LinearMap.toMatrix_mulVec_repr c c (r g) (c.equivFun.symm x)
  simpa only [← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply] using h

theorem arbitrary_lattices_charpoly
    (s : Representation E G (Fin 2 → E))
    (T : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) s))
    [Submodule.IsSpanningLattice E T.toSubmodule]
    (e : Representation.Equiv r s) (g : G) :
    (stableIntegralMatrix r M g).charpoly = (stableIntegralMatrix s T g).charpoly :=
  common_integral_charpoly_of_equiv (algebraMap R E)
    (IsFractionRing.injective R E)
    (stableIntegralMatrix r M) (stableIntegralMatrix s T)
    (((latticeCoordinates r M).trans e).trans (latticeCoordinates s T).symm) g

end Coordinates

section Reduction
variable {R k G : Type*} [CommRing R] [Field k] [Group G]

theorem comparison_of_integral_charpoly
    (r s : G →* Matrix (Fin 2) (Fin 2) R)
    (hp : ∀ g, (r g).charpoly = (s g).charpoly)
    (red : R →+* k)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : IsSemisimplification
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))
      (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification
      (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))
      (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr hs
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r g).map red).trace = ((s g).map red).trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,
      Matrix.charpoly_map,Matrix.charpoly_map,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    change ((r g).map red).det = ((s g).map red).det
    have hpol : ((r g).map red).charpoly = ((s g).map red).charpoly := by
      rw [Matrix.charpoly_map,Matrix.charpoly_map,hp g]
    have h := congrArg (fun p : Polynomial k => p.coeff 0) hpol
    simpa [Matrix.charpoly_fin_two] using h

/-- Every further coefficient-ring extension and reduction gives
isomorphic semisimplifications, without assuming a new intertwiner. -/
theorem every_coefficient_enlargement
    {R' : Type*} [CommRing R']
    (r s : G →* Matrix (Fin 2) (Fin 2) R)
    (hp : ∀ g, (r g).charpoly = (s g).charpoly)
    (j : R →+* R') (red : R' →+* k) :
    ∃ rr ss : G →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification
        (FinalOddness.matrixRep
          (Manuscript38.reductionRepresentation red (integralScalarExtension j r)))
        (FinalOddness.matrixRep rr) ∧
      IsSemisimplification
        (FinalOddness.matrixRep
          (Manuscript38.reductionRepresentation red (integralScalarExtension j s)))
        (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  rw [reduction_scalar_extension,reduction_scalar_extension]
  obtain ⟨rr,hr,hrss⟩ := residual_matrix_semisimplification_exists
    (Manuscript38.reductionRepresentation (red.comp j) r)
  obtain ⟨ss,hs,hsss⟩ := residual_matrix_semisimplification_exists
    (Manuscript38.reductionRepresentation (red.comp j) s)
  letI := hrss
  letI := hsss
  exact ⟨rr,ss,hr,hs,hrss,hsss,
    comparison_of_integral_charpoly r s hp (red.comp j) rr ss hr hs⟩

end Reduction
end
end PaperIII.Manuscript20FinalComparison
