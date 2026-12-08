import PaperIII.ParallelIntegral
import PaperIII.ArchiveCoefficientLattices

/-! The actual common valuation-ring specialization of the existing
stable-lattice comparison, plus functoriality under restriction along
the homomorphism induced by a pointed section. The geometric
construction of that homomorphism and lisse sheaf equivalence are
separate obligations. No new Brauer–Nesbitt proof. -/
namespace PaperIII.Manuscript20And22Comparison
open Matrix StableLatticeAssembly RankTwoSemisimplification
noncomputable section

theorem common_valuation_comparison_of_equiv
    {G F H E : Type*} [Group G] [Field F] [Field H] [Field E]
    (A : ValuationSubring E) (i : F →+* E) (j : H →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i))
    (s : G →* Matrix (Fin 2) (Fin 2) (A.comap j))
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A i) r)))
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A j) s))))
    (rr ss : G →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A))
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
        (integralScalarExtension (valuationRingEmbedding A i) r)))
      (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
        (integralScalarExtension (valuationRingEmbedding A j) s)))
      (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  let r' := integralScalarExtension (valuationRingEmbedding A i) r
  let s' := integralScalarExtension (valuationRingEmbedding A j) s
  have hp := common_integral_charpoly_of_equiv A.subtype A.subtype_injective r' s' e
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation (IsLocalRing.residue A) r'))
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation (IsLocalRing.residue A) s'))
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr hs
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r' g).map (IsLocalRing.residue A)).trace =
      ((s' g).map (IsLocalRing.residue A)).trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,
      Matrix.charpoly_map,Matrix.charpoly_map,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    change ((r' g).map (IsLocalRing.residue A)).det =
      ((s' g).map (IsLocalRing.residue A)).det
    have hpol : ((r' g).map (IsLocalRing.residue A)).charpoly =
        ((s' g).map (IsLocalRing.residue A)).charpoly := by
      rw [Matrix.charpoly_map,Matrix.charpoly_map,hp g]
    have h := congrArg (fun p : Polynomial (IsLocalRing.ResidueField A) => p.coeff 0) hpol
    simpa [Matrix.charpoly_fin_two] using h

theorem reduction_commutes_with_specialization
    {G H R k : Type*} [Group G] [Group H] [CommRing R] [Field k]
    (sectionMap : H →* G) (red : R →+* k) (r : G →* Matrix (Fin 2) (Fin 2) R) :
    Manuscript38.reductionRepresentation red (r.comp sectionMap) =
      (Manuscript38.reductionRepresentation red r).comp sectionMap := by
  apply MonoidHom.ext
  intro g
  rfl

theorem specialization_valuation_base_change
    {G H F E : Type*} [Group G] [Group H] [Field F] [Field E]
    (sectionMap : H →* G) (A : ValuationSubring E) (i : F →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i)) :
    Manuscript38.reductionRepresentation (IsLocalRing.residue A)
      (integralScalarExtension (valuationRingEmbedding A i) (r.comp sectionMap)) =
      (integralScalarExtension (valuationResidueEmbedding A i)
        (Manuscript38.reductionRepresentation (IsLocalRing.residue (A.comap i)) r)).comp sectionMap := by
  rw [valuation_lattice_base_change,reduction_commutes_with_specialization]
  rfl

end
end PaperIII.Manuscript20And22Comparison
