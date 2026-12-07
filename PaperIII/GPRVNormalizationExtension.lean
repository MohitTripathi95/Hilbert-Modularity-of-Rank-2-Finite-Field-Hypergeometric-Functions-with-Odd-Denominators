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
  (hb : b ≫ b = 𝟙 Y)
  (h : a ≫ f = f ≫ b)

def extendInvolution : f.normalization ⟶ f.normalization :=
  f.normalizationDesc (a ≫ f.toNormalization) (f.fromNormalization ≫ b)
    (by
      rw [Category.assoc, ← Category.assoc f.toNormalization,
        Scheme.Hom.toNormalization_fromNormalization, h, Category.assoc, hb, Category.comp_id])

theorem extension_on_source :
    f.toNormalization ≫ extendInvolution f a b hb h = a ≫ f.toNormalization := by
  unfold extendInvolution
  exact f.toNormalization_normalizationDesc _ _ _

theorem extension_on_base :
    extendInvolution f a b hb h ≫ f.fromNormalization = f.fromNormalization ≫ b := by
  have he : extendInvolution f a b hb h ≫ (f.fromNormalization ≫ b) =
      f.fromNormalization := by
    unfold extendInvolution
    exact f.normalizationDesc_comp _ _ _
  have he' := congrArg (fun g : f.normalization ⟶ Y => g ≫ b) he
  simpa only [Category.assoc,hb,Category.comp_id] using he'

theorem extension_squared (ha : a ≫ a = 𝟙 X) :
    extendInvolution f a b hb h ≫ extendInvolution f a b hb h =
      𝟙 f.normalization := by
  apply f.normalization.hom_ext _ _ f.fromNormalization
  · simp only [← Category.assoc, extension_on_source, Category.comp_id, Category.id_comp]
    rw [Category.assoc, extension_on_source, ← Category.assoc, ha, Category.id_comp]
  · rw [Category.assoc, extension_on_base, ← Category.assoc, extension_on_base,
      Category.assoc, hb, Category.comp_id]
  · simp

end
end PaperIII.GPRVNormalizationExtension
