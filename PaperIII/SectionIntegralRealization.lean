import PaperIII.ActualPointedSectionPullback
import PaperIII.Manuscript20LatticeCompletion

/-! Lemma 22: actual pointed specialization and reduction of an integral
representation. The equivalence between a lisse adic system and its
continuous integral realization is a distinct obligation. -/
namespace PaperIII.SectionIntegralRealization
open AlgebraicGeometry CategoryTheory
open ActualSectionFiniteEtaleMonodromy ActualPointedSectionPullback
open StableLatticeAssembly RankTwoSemisimplification
noncomputable section
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (ξ : Spec (CommRingCat.of K) ⟶ U)

abbrev PointedGroup := Aut (finiteEtaleFiber U K Ω ξ)

def finiteFiberPullback (Y : FiniteEtale U) :
    (finiteEtaleFiber U K Ω ξ).obj Y ≃ PulledLift K Ω ξ Y.obj.hom :=
  sectionPullbackEquiv K Ω ξ Y.obj.hom

theorem finiteFiberPullback_action (Y : FiniteEtale U) (σ : Ω ≃ₐ[K] Ω)
    (a : (finiteEtaleFiber U K Ω ξ).obj Y) :
    finiteFiberPullback U K Ω ξ Y
      (((sectionFiniteEtaleMonodromy U K Ω ξ σ).asIso.hom.app Y) a) =
    pulledAction K Ω ξ Y.obj.hom σ (finiteFiberPullback U K Ω ξ Y a) := by
  exact sectionPullback_equivariant K Ω ξ Y.obj.hom σ a

variable {R k : Type*} [CommRing R] [Field k]

def specialize (r : PointedGroup U K Ω ξ →* Matrix (Fin 2) (Fin 2) R) :
    (Ω ≃ₐ[K] Ω) →* Matrix (Fin 2) (Fin 2) R :=
  r.comp (sectionFiniteEtaleMonodromy U K Ω ξ)

theorem residual_fiber (red : R →+* k)
    (r : PointedGroup U K Ω ξ →* Matrix (Fin 2) (Fin 2) R) :
    specialize U K Ω ξ (Manuscript38.reductionRepresentation red r) =
      Manuscript38.reductionRepresentation red (specialize U K Ω ξ r) :=
  (Manuscript20And22Comparison.reduction_commutes_with_specialization
    (sectionFiniteEtaleMonodromy U K Ω ξ) red r).symm

variable {F H E : Type*} [Field F] [Field H] [Field E]
    (A : ValuationSubring E) (i : F →+* E) (j : H →+* E)

theorem residual_fiber_after_extension
    (r : PointedGroup U K Ω ξ →* Matrix (Fin 2) (Fin 2) (A.comap i)) :
    Manuscript38.reductionRepresentation (IsLocalRing.residue A)
      (integralScalarExtension (valuationRingEmbedding A i) (specialize U K Ω ξ r)) =
    specialize U K Ω ξ (integralScalarExtension (valuationResidueEmbedding A i)
      (Manuscript38.reductionRepresentation (IsLocalRing.residue (A.comap i)) r)) :=
  Manuscript20And22Comparison.specialization_valuation_base_change
    (sectionFiniteEtaleMonodromy U K Ω ξ) A i r

theorem compare_specialized_lattices
    (r : PointedGroup U K Ω ξ →* Matrix (Fin 2) (Fin 2) (A.comap i))
    (s : (Ω ≃ₐ[K] Ω) →* Matrix (Fin 2) (Fin 2) (A.comap j))
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A i) (specialize U K Ω ξ r))))
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A j) s)))) :
    ∃ rr ss : (Ω ≃ₐ[K] Ω) →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A),
      IsSemisimplification (FinalOddness.matrixRep
        (specialize U K Ω ξ (integralScalarExtension (valuationResidueEmbedding A i)
          (Manuscript38.reductionRepresentation (IsLocalRing.residue (A.comap i)) r))))
        (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep
        (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
          (integralScalarExtension (valuationRingEmbedding A j) s)))
        (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  rw [← residual_fiber_after_extension U K Ω ξ A i r]
  exact Manuscript20LatticeCompletion.specialized_valuation_semisimplifications_exist
    (sectionFiniteEtaleMonodromy U K Ω ξ) A i j r s e

end
end PaperIII.SectionIntegralRealization
