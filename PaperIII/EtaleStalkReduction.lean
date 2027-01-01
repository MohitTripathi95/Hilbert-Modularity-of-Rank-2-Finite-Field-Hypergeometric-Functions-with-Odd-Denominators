import Mathlib
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Point.Over
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Actual geometric stalk on the big etale site over a scheme.
For a sheaf of modules and the multiplication map by a uniformizer,
the cokernel is the reduction. The geometric stalk preserves this
cokernel, including its canonical quotient map. The construction
uses actual scheme points and the stalk/skyscraper adjunction,
not a supplied abstract group restriction. Identification with the
small etale lisse Galois representation is still separate. -/
namespace PaperIII.EtaleStalkReduction
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u

-- The big site has objects in Type (u+1). Use that universe for
-- coefficient ring AND modules so the same-universe filtered-colimit
-- preservation instance applies. Small coefficient rings can be
-- universe-lifted before using this construction.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

-- Fix the size parameters of the product/colimit instances used by
-- the point of the site, rather than asking unification to solve max
-- universe metavariables at the adjunction.
local instance stalkModuleLimits (R : Type (u+1)) [CommRing R] :
    HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u+1}

local instance stalkModuleColimits (R : Type (u+1)) [CommRing R] :
    HasColimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  by
    -- Fix the source size and coefficient-object universe through the
    -- explicit additive-group colimit instance, not positional levels.
    let h : HasColimitsOfSize.{u,u} (AddCommGrpCat.{u+1}) := inferInstance
    exact @ModuleCat.hasColimitsOfSize R _ h

local instance bigSiteSheafify (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasSheafify (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R) := by
  infer_instance

local instance bigSiteFiniteColimits (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasFiniteColimits (Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)) := by
  infer_instance

def point (U : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ U) :
    (Scheme.etaleTopology.over U).Point :=
  (Scheme.geometricFiber Ω).over x

def stalk (U : Scheme.{u}) (Ω : Type u) (R : Type (u+1)) [Field Ω] [IsSepClosed Ω]
    [CommRing R] (x : Spec (CommRingCat.of Ω) ⟶ U) :
    Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R) ⥤ ModuleCat.{u+1} R :=
  (point U Ω x).sheafFiber

instance stalk_leftAdjoint (U : Scheme.{u}) (Ω : Type u) (R : Type (u+1))
    [Field Ω] [IsSepClosed Ω] [CommRing R]
    (x : Spec (CommRingCat.of Ω) ⟶ U) :
    (stalk U Ω R x).IsLeftAdjoint := by
  unfold stalk
  exact ((point U Ω x).skyscraperSheafAdjunction (A := ModuleCat.{u+1} R)).isLeftAdjoint

def stalkReduction (U : Scheme.{u}) (Ω : Type u) (R : Type (u+1))
    [Field Ω] [IsSepClosed Ω] [CommRing R]
    (x : Spec (CommRingCat.of Ω) ⟶ U)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) :
    (stalk U Ω R x).obj (cokernel μ) ≅
      cokernel ((stalk U Ω R x).map μ) :=
  PreservesCokernel.iso (stalk U Ω R x) μ

theorem stalkReduction_quotient (U : Scheme.{u}) (Ω : Type u) (R : Type (u+1))
    [Field Ω] [IsSepClosed Ω] [CommRing R]
    (x : Spec (CommRingCat.of Ω) ⟶ U)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) :
    (stalk U Ω R x).map (cokernel.π μ) ≫ (stalkReduction U Ω R x μ).hom =
      cokernel.π ((stalk U Ω R x).map μ) :=
  PreservesCokernel.π_iso_hom (stalk U Ω R x) μ

def sectionGeometricPoint (U : Scheme.{u}) (K Ω : Type u)
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    (ξ : Spec (CommRingCat.of K) ⟶ U) :
    Spec (CommRingCat.of Ω) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ

def specializationReduction (U : Scheme.{u}) (K Ω : Type u) (R : Type (u+1))
    [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [CommRing R]
    (ξ : Spec (CommRingCat.of K) ⟶ U)
    {T : Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R)}
    (μ : T ⟶ T) :
    (stalk U Ω R (sectionGeometricPoint U K Ω ξ)).obj (cokernel μ) ≅
      cokernel ((stalk U Ω R (sectionGeometricPoint U K Ω ξ)).map μ) :=
  stalkReduction U Ω R (sectionGeometricPoint U K Ω ξ) μ

end
end PaperIII.EtaleStalkReduction
