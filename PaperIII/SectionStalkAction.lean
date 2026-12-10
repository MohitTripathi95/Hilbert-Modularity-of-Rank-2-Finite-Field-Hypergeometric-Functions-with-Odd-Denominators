import PaperIII.EtaleStalkReduction
import Mathlib.CategoryTheory.Sites.Point.Category

/-! The section-induced geometric point automorphisms are actual
precomposition by Spec of field automorphisms. Their action on the
geometric stalk intertwines the canonical cokernel comparison.
This does not yet identify the small-etale fundamental group. -/
namespace PaperIII.SectionStalkAction
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction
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

def specAutomorphism (σ : Ω ≃ₐ[K] Ω) :
    Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

theorem specAutomorphism_over (σ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω σ ≫ sectionGeometricPoint U K Ω ξ =
      sectionGeometricPoint U K Ω ξ := by
  unfold specAutomorphism sectionGeometricPoint
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  ext a
  exact σ.commutes a

set_option backward.isDefEq.respectTransparency false in
def sectionPointEnd (σ : Ω ≃ₐ[K] Ω) :
    point U Ω (sectionGeometricPoint U K Ω ξ) ⟶
      point U Ω (sectionGeometricPoint U K Ω ξ) where
  hom :=
    { app := fun Y => ↾fun z =>
        ⟨specAutomorphism K Ω σ ≫ z.1, by
          change {a : Spec (CommRingCat.of Ω) ⟶ Y.left //
            a ≫ Y.hom = sectionGeometricPoint U K Ω ξ} at z
          exact (Category.assoc (specAutomorphism K Ω σ) z.1 Y.hom).trans
            ((congrArg (fun a => specAutomorphism K Ω σ ≫ a) z.property).trans
              (specAutomorphism_over U K Ω ξ σ))⟩
      naturality := by
        intro Y Z f
        apply ConcreteCategory.hom_ext
        intro z
        change {a : Spec (CommRingCat.of Ω) ⟶ Y.left //
          a ≫ Y.hom = sectionGeometricPoint U K Ω ξ} at z
        apply Subtype.ext
        change specAutomorphism K Ω σ ≫ (z.1 ≫ f.left) =
          (specAutomorphism K Ω σ ≫ z.1) ≫ f.left
        exact (Category.assoc _ _ _).symm }

variable (R : Type (u+1)) [CommRing R]

def sectionStalkEnd (σ : Ω ≃ₐ[K] Ω) :
    stalk U Ω R (sectionGeometricPoint U K Ω ξ) ⟶
      stalk U Ω R (sectionGeometricPoint U K Ω ξ) :=
  (sectionPointEnd U K Ω ξ σ).sheafFiber

theorem sectionStalkEnd_naturality (σ : Ω ≃ₐ[K] Ω)
    {T T' : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (f : T ⟶ T') :
    (stalk U Ω R (sectionGeometricPoint U K Ω ξ)).map f ≫
      (sectionStalkEnd U K Ω ξ R σ).app T' =
      (sectionStalkEnd U K Ω ξ R σ).app T ≫
        (stalk U Ω R (sectionGeometricPoint U K Ω ξ)).map f :=
  (sectionStalkEnd U K Ω ξ R σ).naturality f

/-- The actual section-induced action on the residual stalk, transported
through the canonical quotient, satisfies the quotient-map relation. -/
theorem sectionStalkEnd_reduction (σ : Ω ≃ₐ[K] Ω)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) :
    (stalk U Ω R (sectionGeometricPoint U K Ω ξ)).map (cokernel.π μ) ≫
      (sectionStalkEnd U K Ω ξ R σ).app (cokernel μ) ≫
      (specializationReduction U K Ω R ξ μ).hom =
    (sectionStalkEnd U K Ω ξ R σ).app T ≫
      cokernel.π ((stalk U Ω R (sectionGeometricPoint U K Ω ξ)).map μ) := by
  rw [← Category.assoc, sectionStalkEnd_naturality, Category.assoc]
  exact congrArg (fun a => (sectionStalkEnd U K Ω ξ R σ).app T ≫ a)
    (stalkReduction_quotient U Ω R (sectionGeometricPoint U K Ω ξ) μ)

end
end PaperIII.SectionStalkAction
