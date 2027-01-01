import PaperIII.ActualResidualStalkRepresentation

/-! Functoriality of the actual residual section-stalk representation
for morphisms commuting with the endomorphisms being reduced.
This is a supporting result for Lemma 22, not a lisse correspondence. -/
namespace PaperIII.ResidualStalkNaturality
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionQuotientEquivariance
noncomputable section
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local instance stalkModuleLimits (R : Type (u+1)) [CommRing R] :
    HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) := ModuleCat.hasLimitsOfSize.{u,u,u+1,u+1}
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
variable {T S : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) (ν : S ⟶ S) (f : T ⟶ S) (h : μ ≫ f = f ≫ ν)

def residualStalkMap : cokernel ((F).map μ) ⟶ cokernel ((F).map ν) :=
  cokernel.desc ((F).map μ) ((F).map f ≫ cokernel.π ((F).map ν)) (by
    rw [← Category.assoc, ← (F).map_comp, h, (F).map_comp, Category.assoc,
      cokernel.condition, comp_zero])

theorem residualStalkMap_π :
    cokernel.π ((F).map μ) ≫ residualStalkMap U K Ω ξ R μ ν f h =
      (F).map f ≫ cokernel.π ((F).map ν) :=
  cokernel.π_desc _ _ _

theorem residualStalkMap_equivariant (σ : Ω ≃ₐ[K] Ω) :
    quotientAction U K Ω ξ R σ μ ≫ residualStalkMap U K Ω ξ R μ ν f h =
      residualStalkMap U K Ω ξ R μ ν f h ≫ quotientAction U K Ω ξ R σ ν := by
  apply (cancel_epi (cokernel.π ((F).map μ))).mp
  rw [← Category.assoc, ← Category.assoc]
  unfold quotientAction
  rw [cokernel.π_desc, residualStalkMap_π, Category.assoc, residualStalkMap_π,
    ← Category.assoc, ← sectionStalkEnd_naturality, Category.assoc,
    Category.assoc, cokernel.π_desc]

end
end PaperIII.ResidualStalkNaturality
