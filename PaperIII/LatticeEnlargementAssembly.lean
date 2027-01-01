import PaperIII.Manuscript20FinalComparison

/-! Join the arbitrary stable-lattice characteristic polynomial result
to every subsequent coefficient extension and reduction. -/
namespace PaperIII.LatticeEnlargementAssembly
open Manuscript20LatticeCompletion Manuscript20FinalComparison StableLatticeAssembly
open RankTwoSemisimplification
noncomputable section
variable {R E G k R' : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E] [Module.IsTorsionFree R E]
  [Group G] [Field k] [CommRing R']

theorem arbitrary_lattice_enlargement
    (r s : Representation E G (Fin 2 → E))
    (M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    (T : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) s))
    [Submodule.IsSpanningLattice E M.toSubmodule]
    [Submodule.IsSpanningLattice E T.toSubmodule]
    (e : Representation.Equiv r s) (j : R →+* R') (red : R' →+* k) :
    ∃ rr ss : G →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification
        (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red
          (integralScalarExtension j (stableIntegralMatrix r M))))
        (FinalOddness.matrixRep rr) ∧
      IsSemisimplification
        (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red
          (integralScalarExtension j (stableIntegralMatrix s T))))
        (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  every_coefficient_enlargement (stableIntegralMatrix r M) (stableIntegralMatrix s T)
    (arbitrary_lattices_charpoly r M s T e) j red

end
end PaperIII.LatticeEnlargementAssembly
