/- Assembled by AxiomProver. Selectively ported from the supplied archive
Geometry/Etale/Proetale.lean, retaining its actual site constructions. -/

module

public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Equivalence

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.ProEt

universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
def map (f : X ⟶ Y) [WeaklyEtale f] : X.ProEt ⥤ Y.ProEt :=
  MorphismProperty.Over.map ⊤ (show WeaklyEtale f from inferInstance)

@[simp] theorem map_obj_left (f : X ⟶ Y) [WeaklyEtale f] (U : X.ProEt) :
    ((map f).obj U).left = U.left := rfl

@[simp] theorem map_obj_hom (f : X ⟶ Y) [WeaklyEtale f] (U : X.ProEt) :
    ((map f).obj U).hom = U.hom ≫ f := rfl

def mapEquivalence (e : X ≅ Y) : X.ProEt ≌ Y.ProEt where
  functor := map e.hom
  inverse := map e.inv
  unitIso := NatIso.ofComponents (fun U =>
    MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 U.left ≫ ((U.hom ≫ e.hom) ≫ e.inv) = U.hom
      simp))
  counitIso := NatIso.ofComponents (fun U =>
    MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 U.left ≫ U.hom = (U.hom ≫ e.inv) ≫ e.hom
      simp))
  functor_unitIso_comp U := by
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 U.left ≫ 𝟙 U.left = 𝟙 U.left
    simp

theorem precoverage_comap_map (f : X ⟶ Y) [WeaklyEtale f] :
    (precoverage Y).comap (map f) = precoverage X := by
  rw [precoverage, ← Precoverage.comap_comp]
  rfl

instance precoverage_isStableUnderBaseChange (X : Scheme.{u}) :
    (precoverage X).IsStableUnderBaseChange :=
  inferInstanceAs (proetalePrecoverage.comap (ProEt.forget X ⋙ Over.forget X)).IsStableUnderBaseChange

instance map_isContinuous (e : X ≅ Y) :
    (map e.hom).IsContinuous (topology X) (topology Y) := by
  have : (map e.hom).IsEquivalence := (mapEquivalence e).isEquivalence_functor
  apply Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
  rw [precoverage_comap_map]

instance map_isCocontinuous (e : X ≅ Y) :
    (map e.hom).IsCocontinuous (topology X) (topology Y) := by
  have : (mapEquivalence e).inverse.IsContinuous (topology Y) (topology X) :=
    map_isContinuous e.symm
  exact ((mapEquivalence e).toAdjunction.isCocontinuous_iff_coverPreserving
    (topology X) (topology Y)).2 (CoverPreserving.of_isContinuous _ _ _)

instance mapEquivalence_inverse_isDenseSubsite (e : X ≅ Y) :
    (mapEquivalence e).inverse.IsDenseSubsite (topology Y) (topology X) := by
  have : (mapEquivalence e).functor.IsCocontinuous (topology X) (topology Y) :=
    map_isCocontinuous e
  have : (mapEquivalence e).inverse.IsCocontinuous (topology Y) (topology X) :=
    map_isCocontinuous e.symm
  exact (mapEquivalence e).isDenseSubsite_inverse_of_isCocontinuous _ _

def sheafEquivalence (e : X ≅ Y) (A : Type*) [Category* A] :
    Sheaf (topology Y) A ≌ Sheaf (topology X) A :=
  (mapEquivalence e.symm).sheafCongr (topology Y) (topology X) A

def ellAdicSheafIso (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime] :
    (sheafEquivalence e AddCommGrpCat.{u}).functor.obj (Y.ellAdicSheaf ℓ) ≅
      X.ellAdicSheaf ℓ :=
  ObjectProperty.isoMk _ (Iso.refl _)

@[simp] theorem ellAdicSheafIso_hom_app (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime]
    (U : X.ProEt) (s : C(U.left, ℤ_[ℓ])) :
    (ellAdicSheafIso e ℓ).hom.hom.app (Opposite.op U) s = s := rfl

end AlgebraicGeometry.Scheme.ProEt
