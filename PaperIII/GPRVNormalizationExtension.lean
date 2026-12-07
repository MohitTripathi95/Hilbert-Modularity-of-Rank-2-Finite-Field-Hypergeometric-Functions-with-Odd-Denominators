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


/-- The extension is an actual automorphism of the normalization,
with its own inverse. The finite smooth proper Euler model still
needs to be constructed from the manuscript's specific curve. -/
def normalizedInvolutionIso (hb : b ≫ b = 𝟙 Y) (h : a ≫ f = f ≫ b)
    (ha : a ≫ a = 𝟙 X) : f.normalization ≅ f.normalization where
  hom := extendInvolution f a b hb h
  inv := extendInvolution f a b hb h
  hom_inv_id := extension_squared f a b hb h ha
  inv_hom_id := extension_squared f a b hb h ha

section CharacterFactors
variable {C D V : Type*} [Field C] [Group D] [AddCommGroup V] [Module C V]

/-- A labelled deck-character submodule in a realization. -/
def deckEigenspace (d : Representation C D V) (chi : D → C) : Submodule C V where
  carrier := {v | ∀ g, d g v = chi g • v}
  zero_mem' := by intro g; simp
  add_mem' := by intro u v hu hv g; rw [map_add,hu g,hv g,smul_add]
  smul_mem' := by intro c v hv g; rw [map_smul,hv g,smul_comm c (chi g)]

/-- An involution conjugating the deck action by inversion sends the
character factor to the inverse-character factor, with inverse itself. -/
def inverseCharacterEquiv (d : Representation C D V) (chi : D → C)
    (J : V ≃ₗ[C] V) (hJ : ∀ g v, d g (J v) = J (d g⁻¹ v))
    (hJ2 : ∀ v, J (J v) = v) :
    deckEigenspace d chi ≃ₗ[C] deckEigenspace d (fun g => chi g⁻¹) where
  toFun v := ⟨J v, by
    intro g
    change d g (J v) = chi g⁻¹ • J v
    rw [hJ,v.property g⁻¹,map_smul]⟩
  invFun v := ⟨J v, by
    intro g
    change d g (J v) = chi g • J v
    rw [hJ,v.property g⁻¹,map_smul]
    simp⟩
  left_inv v := Subtype.ext (hJ2 v)
  right_inv v := Subtype.ext (hJ2 v)
  map_add' v w := Subtype.ext (J.map_add v w)
  map_smul' c v := Subtype.ext (J.map_smul c v)

/-- Any commuting Frobenius endomorphism restricts to the actual
labelled character submodule. -/
def deckFrobenius (d : Representation C D V) (chi : D → C)
    (F : Module.End C V) (hF : ∀ g v, d g (F v) = F (d g v)) :
    Module.End C (deckEigenspace d chi) where
  toFun v := ⟨F v,by
    intro g
    change d g (F v) = chi g • F v
    rw [hF,v.property g,map_smul]⟩
  map_add' v w := Subtype.ext (F.map_add v w)
  map_smul' c v := Subtype.ext (F.map_smul c v)

theorem inverse_character_frobenius_equivariant
    (d : Representation C D V) (chi : D → C)
    (J : V ≃ₗ[C] V) (hJ : ∀ g v, d g (J v) = J (d g⁻¹ v))
    (hJ2 : ∀ v, J (J v) = v)
    (F : Module.End C V) (hF : ∀ g v, d g (F v) = F (d g v))
    (hcomm : ∀ v, J (F v) = F (J v))
    (v : deckEigenspace d chi) :
    inverseCharacterEquiv d chi J hJ hJ2 (deckFrobenius d chi F hF v) =
      deckFrobenius d (fun g => chi g⁻¹) F hF
        (inverseCharacterEquiv d chi J hJ hJ2 v) :=
  Subtype.ext (hcomm v)
end CharacterFactors

end
end PaperIII.GPRVNormalizationExtension
