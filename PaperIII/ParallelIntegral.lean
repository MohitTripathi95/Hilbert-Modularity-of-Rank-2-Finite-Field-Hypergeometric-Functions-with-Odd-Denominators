import PaperIII.StableLatticeAssembly
import PaperIII.AbsoluteRankTwoSchur

/-! Track B: comparison over actual valuation subrings and lifting
irreducibility from the associated graded. -/
namespace PaperIII.ParallelIntegral
open Matrix StableLatticeAssembly RankTwoSemisimplification
noncomputable section
variable {G E F H : Type*} [Group G] [Field E] [Field F] [Field H]

theorem common_valuation_residual_comparison
    (A : ValuationSubring E) (i : F →+* E) (j : H →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i))
    (s : G →* Matrix (Fin 2) (Fin 2) (A.comap j))
    (P : Matrix (Fin 2) (Fin 2) E) (hP : IsUnit P.det)
    (h : ∀ g, (r g).map (i.comp (A.comap i).subtype) =
      P*(s g).map (j.comp (A.comap j).subtype)*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A))
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation
        ((IsLocalRing.residue A).comp (valuationRingEmbedding A i)) r))
      (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation
        ((IsLocalRing.residue A).comp (valuationRingEmbedding A j)) s))
      (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  apply distinct_coefficient_lattices (valuationRingEmbedding A i)
    (valuationRingEmbedding A j) A.subtype A.subtype_injective
    (IsLocalRing.residue A) r s P hP _ rr ss hr hs
  intro g
  rw [valuation_ring_embedding_commutes,valuation_ring_embedding_commutes]
  exact h g

theorem irreducible_graded_implies_original {k : Type*} [Field k]
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (FinalOddness.matrixRep s)]
    (h : IsSemisimplification (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :
    Representation.IsIrreducible (FinalOddness.matrixRep r) :=
  (irreducible_semisimplification_lifts _ _ h).1

end
end PaperIII.ParallelIntegral
