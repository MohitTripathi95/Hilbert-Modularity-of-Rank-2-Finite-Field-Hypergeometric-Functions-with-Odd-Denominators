import PaperIII.SectionStalkGroup
import PaperIII.FiniteEtaleSection
import PaperIII.Manuscript20And22Comparison

/-! Actual section-stalk reduction and finite-etale section restriction.
The full lisse adic sheaf/continuous representation equivalence remains
a distinct geometric obligation. -/
namespace PaperIII.SectionQuotientEquivariance
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

local instance stalkModuleLimits (R : Type (u+1)) [CommRing R] :
    HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u+1}
local instance stalkModuleColimits (R : Type (u+1)) [CommRing R] :
    HasColimitsOfSize.{u,u} (ModuleCat.{u+1} R) := by
  let h : HasColimitsOfSize.{u,u} (AddCommGrpCat.{u+1}) := inferInstance
  exact @ModuleCat.hasColimitsOfSize R _ h
local instance bigSiteSheafify (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasSheafify (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R) := inferInstance
local instance bigSiteFiniteColimits (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := inferInstance

variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
local notation "F" => stalk U Ω R (sectionGeometricPoint U K Ω ξ)

def quotientAction (σ : Ω ≃ₐ[K] Ω)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) : cokernel ((F).map μ) ⟶ cokernel ((F).map μ) :=
  cokernel.desc ((F).map μ) ((sectionStalkEnd U K Ω ξ R σ).app T ≫ cokernel.π ((F).map μ)) (by
    rw [← Category.assoc, sectionStalkEnd_naturality, Category.assoc,
      cokernel.condition, comp_zero])

theorem quotientAction_commutes (σ : Ω ≃ₐ[K] Ω)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) :
    (sectionStalkEnd U K Ω ξ R σ).app (cokernel μ) ≫
      (specializationReduction U K Ω R ξ μ).hom =
    (specializationReduction U K Ω R ξ μ).hom ≫
      quotientAction U K Ω ξ R σ μ := by
  apply (cancel_epi ((F).map (cokernel.π μ))).mp
  rw [← Category.assoc,sectionStalkEnd_reduction,← Category.assoc]
  rw [show (F).map (cokernel.π μ) ≫ (specializationReduction U K Ω R ξ μ).hom =
    cokernel.π ((F).map μ) from stalkReduction_quotient U Ω R _ μ]
  exact (cokernel.π_desc _ _ _).symm

theorem actual_section_reduction {A k : Type*} [CommRing A] [Field k]
    (red : A →+* k)
    (r : Aut (FiniteEtaleSection.fibre U K Ω ξ) →* Matrix (Fin 2) (Fin 2) A) :
    Manuscript38.reductionRepresentation red
      (r.comp (FiniteEtaleSection.sectionHom U K Ω ξ)) =
      (Manuscript38.reductionRepresentation red r).comp
        (FiniteEtaleSection.sectionHom U K Ω ξ) :=
  Manuscript20And22Comparison.reduction_commutes_with_specialization
    (FiniteEtaleSection.sectionHom U K Ω ξ) red r

end
end PaperIII.SectionQuotientEquivariance
