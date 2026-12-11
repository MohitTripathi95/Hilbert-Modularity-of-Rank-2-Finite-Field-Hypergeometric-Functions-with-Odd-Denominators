import PaperIII.SectionStalkAction
import Mathlib.CategoryTheory.Sites.Point.Category

/-! The section-induced geometric point automorphisms are actual
precomposition by Spec of field automorphisms. Their action on the
geometric stalk intertwines the canonical cokernel comparison.
This does not yet identify the small-etale fundamental group. -/
namespace PaperIII.SectionStalkGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

local instance stalkModuleLimits (R : Type (u+1)) [CommRing R] :
    HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u+1}

local instance stalkModuleColimits (R : Type (u+1)) [CommRing R] :
    HasColimitsOfSize.{u,u} (ModuleCat.{u+1} R) := by
  let h : HasColimitsOfSize.{u,u} (AddCommGrpCat.{u+1}) := inferInstance
  exact @ModuleCat.hasColimitsOfSize R _ h

local instance bigSiteSheafify (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasSheafify (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R) := by
  infer_instance

local instance bigSiteFiniteColimits (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance

variable (U : Scheme.{u}) (K Ω : Type u)
  [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (ξ : Spec (CommRingCat.of K) ⟶ U)

theorem specAutomorphism_one :
    specAutomorphism K Ω (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  unfold specAutomorphism
  have h : CommRingCat.ofHom ((1 : Ω ≃ₐ[K] Ω).toRingHom) =
      𝟙 (CommRingCat.of Ω) := by ext a; rfl
  rw [h]
  exact Spec.map_id _

theorem specAutomorphism_mul (σ τ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω (σ*τ) =
      specAutomorphism K Ω σ ≫ specAutomorphism K Ω τ := by
  unfold specAutomorphism
  rw [← Spec.map_comp]
  congr 1
  ext a
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem sectionPointEnd_one :
    sectionPointEnd U K Ω ξ (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro z
  change {a : Spec (CommRingCat.of Ω) ⟶ Y.left //
    a ≫ Y.hom = sectionGeometricPoint U K Ω ξ} at z
  apply Subtype.ext
  change specAutomorphism K Ω (1 : Ω ≃ₐ[K] Ω) ≫ z.1 = z.1
  rw [specAutomorphism_one,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem sectionPointEnd_mul (σ τ : Ω ≃ₐ[K] Ω) :
    sectionPointEnd U K Ω ξ (σ*τ) =
      sectionPointEnd U K Ω ξ σ ≫ sectionPointEnd U K Ω ξ τ := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro z
  change {a : Spec (CommRingCat.of Ω) ⟶ Y.left //
    a ≫ Y.hom = sectionGeometricPoint U K Ω ξ} at z
  apply Subtype.ext
  change specAutomorphism K Ω (σ*τ) ≫ z.1 =
    specAutomorphism K Ω σ ≫ (specAutomorphism K Ω τ ≫ z.1)
  rw [specAutomorphism_mul,Category.assoc]

variable (R : Type (u+1)) [CommRing R]

theorem sectionStalkEnd_one :
    sectionStalkEnd U K Ω ξ R (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  unfold sectionStalkEnd
  rw [sectionPointEnd_one,GrothendieckTopology.Point.Hom.sheafFiber_id]
  rfl

theorem sectionStalkEnd_mul (σ τ : Ω ≃ₐ[K] Ω) :
    sectionStalkEnd U K Ω ξ R (σ*τ) =
      sectionStalkEnd U K Ω ξ R τ ≫ sectionStalkEnd U K Ω ξ R σ := by
  unfold sectionStalkEnd
  rw [sectionPointEnd_mul,GrothendieckTopology.Point.Hom.sheafFiber_comp]
  rfl

/-- The two contravariant constructions give the conventional left
linear representation: categorical composition is opposite to endomorphism multiplication. -/
def sectionStalkRepresentation
    (T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) :
    Representation R (Ω ≃ₐ[K] Ω)
      ((stalk U Ω R (sectionGeometricPoint U K Ω ξ)).obj T) where
  toFun σ := ((sectionStalkEnd U K Ω ξ R σ).app T).hom
  map_one' := by
    rw [sectionStalkEnd_one]
    rfl
  map_mul' σ τ := by
    rw [sectionStalkEnd_mul]
    rfl

/-- The actual fibre functor restricted to objects of the small
étale category, with the induced field-automorphism action. -/
def smallEtaleFiber : U.Etale ⥤ Type u :=
  Scheme.Etale.forget U ⋙ (point U Ω (sectionGeometricPoint U K Ω ξ)).fiber

def smallEtaleFiberEnd (σ : Ω ≃ₐ[K] Ω) :
    smallEtaleFiber U K Ω ξ ⟶ smallEtaleFiber U K Ω ξ :=
  Functor.whiskerLeft (Scheme.Etale.forget U) (sectionPointEnd U K Ω ξ σ).hom

theorem smallEtaleFiberEnd_one :
    smallEtaleFiberEnd U K Ω ξ (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  unfold smallEtaleFiberEnd
  rw [sectionPointEnd_one]
  rfl

theorem smallEtaleFiberEnd_mul (σ τ : Ω ≃ₐ[K] Ω) :
    smallEtaleFiberEnd U K Ω ξ (σ*τ) =
      smallEtaleFiberEnd U K Ω ξ τ ≫ smallEtaleFiberEnd U K Ω ξ σ := by
  unfold smallEtaleFiberEnd
  rw [sectionPointEnd_mul]
  rfl

end
end PaperIII.SectionStalkGroup
