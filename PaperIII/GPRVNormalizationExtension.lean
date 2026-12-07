import PaperIII.GPRVInversionChart
import Mathlib.AlgebraicGeometry.Normalization
/-! The relative normalization extends an involution of a cover
which covers an involution of the base. This is a genuine scheme-level
universal-property argument. The actual Euler function-field map and
finiteness/smoothness of its projective normalization are not assumed
proved by this module. -/
namespace PaperIII.GPRVNormalizationExtension
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [QuasiCompact f] [QuasiSeparated f]
  (a : X ⟶ X) (b : Y ⟶ Y) [IsIso b]
 
def extendInvolution (hb : b ≫ b = 𝟙 Y) (h : a ≫ f = f ≫ b) : f.normalization ⟶ f.normalization :=
  f.normalizationDesc (a ≫ f.toNormalization) (f.fromNormalization ≫ b)
    (by
      calc
        f = (f ≫ b) ≫ b := by rw [Category.assoc, hb, Category.comp_id]
        _ = (a ≫ f) ≫ b := by rw [h]
        _ = (a ≫ f.toNormalization) ≫ (f.fromNormalization ≫ b) := by
          simp only [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc])

theorem extension_on_source (hb : b ≫ b = 𝟙 Y) (h : a ≫ f = f ≫ b) :
    f.toNormalization ≫ extendInvolution f a b hb h = a ≫ f.toNormalization := by
  unfold extendInvolution
  exact f.toNormalization_normalizationDesc _ _ _

theorem extension_on_base (hb : b ≫ b = 𝟙 Y) (h : a ≫ f = f ≫ b) :
    extendInvolution f a b hb h ≫ f.fromNormalization = f.fromNormalization ≫ b := by
  have he : extendInvolution f a b hb h ≫ (f.fromNormalization ≫ b) =
      f.fromNormalization := by
    unfold extendInvolution
    exact f.normalizationDesc_comp _ _ _
  have he' := congrArg (fun g : f.normalization ⟶ Y => g ≫ b) he
  simpa only [Category.assoc,hb,Category.comp_id] using he'

theorem extension_squared (hb : b ≫ b = 𝟙 Y) (h : a ≫ f = f ≫ b) (ha : a ≫ a = 𝟙 X) :
    extendInvolution f a b hb h ≫ extendInvolution f a b hb h =
      𝟙 f.normalization := by
  let e := extendInvolution f a b hb h
  have hs : f.toNormalization ≫ e = a ≫ f.toNormalization :=
    extension_on_source f a b hb h
  have ht : e ≫ f.fromNormalization = f.fromNormalization ≫ b :=
    extension_on_base f a b hb h
  change e ≫ e = 𝟙 f.normalization
  apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
  · calc
      f.toNormalization ≫ (e ≫ e) = (f.toNormalization ≫ e) ≫ e :=
        (Category.assoc _ _ _).symm
      _ = (a ≫ f.toNormalization) ≫ e := by rw [hs]
      _ = a ≫ (f.toNormalization ≫ e) := Category.assoc _ _ _
      _ = a ≫ (a ≫ f.toNormalization) := by rw [hs]
      _ = f.toNormalization ≫ 𝟙 f.normalization := by
        rw [← Category.assoc, ha, Category.id_comp, Category.comp_id]
  · calc
      (e ≫ e) ≫ f.fromNormalization = e ≫ (e ≫ f.fromNormalization) :=
        Category.assoc _ _ _
      _ = e ≫ (f.fromNormalization ≫ b) := by rw [ht]
      _ = (e ≫ f.fromNormalization) ≫ b := (Category.assoc _ _ _).symm
      _ = (f.fromNormalization ≫ b) ≫ b := by rw [ht]
      _ = f.fromNormalization := by rw [Category.assoc, hb, Category.comp_id]
  · simp

end
end PaperIII.GPRVNormalizationExtension
