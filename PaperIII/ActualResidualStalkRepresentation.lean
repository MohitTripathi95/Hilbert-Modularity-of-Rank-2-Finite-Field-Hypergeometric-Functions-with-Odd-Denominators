import PaperIII.SectionQuotientEquivariance

/-! The actual induced action on the cokernel of the stalk multiplication
map is a representation, and the canonical specialization isomorphism
is an equivariant linear equivalence. Lisse adic/fundamental group
identification is not asserted. -/
namespace PaperIII.ActualResidualStalkRepresentation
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


open SectionQuotientEquivariance

variable {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T)

theorem quotientAction_one :
    quotientAction U K Ω ξ R (1 : Ω ≃ₐ[K] Ω) μ = 𝟙 _ := by
  apply (cancel_epi (specializationReduction U K Ω R ξ μ).hom).mp
  rw [← quotientAction_commutes,sectionStalkEnd_one]
  simp

theorem quotientAction_mul (σ τ : Ω ≃ₐ[K] Ω) :
    quotientAction U K Ω ξ R (σ*τ) μ =
      quotientAction U K Ω ξ R τ μ ≫ quotientAction U K Ω ξ R σ μ := by
  apply (cancel_epi (specializationReduction U K Ω R ξ μ).hom).mp
  rw [← quotientAction_commutes,sectionStalkEnd_mul,NatTrans.comp_app,Category.assoc]
  rw [quotientAction_commutes U K Ω ξ R σ μ, ← Category.assoc,
    quotientAction_commutes U K Ω ξ R τ μ, Category.assoc]

def quotientRepresentation :
    Representation R (Ω ≃ₐ[K] Ω)
      (cokernel (C := ModuleCat.{u+1} R) ((F).map μ)) where
  toFun σ := (quotientAction U K Ω ξ R σ μ).hom
  map_one' := by rw [quotientAction_one]; rfl
  map_mul' σ τ := by rw [quotientAction_mul]; rfl

def equivariantSpecialization :
    Representation.Equiv (sectionStalkRepresentation U K Ω ξ R (cokernel μ))
      (quotientRepresentation U K Ω ξ R μ) := by
  refine Representation.Equiv.mk (specializationReduction U K Ω R ξ μ).toLinearEquiv ?_
  intro g
  apply LinearMap.ext
  intro v
  exact congrArg (fun f => f.hom v) (quotientAction_commutes U K Ω ξ R g μ)

end
end PaperIII.ActualResidualStalkRepresentation
