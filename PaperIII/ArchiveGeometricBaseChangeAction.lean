/- Assembled by AxiomProver; selected actual scheme-level proofs
from Geometry/TateModule.lean, Geometry/Etale/Cohomology/Galois.lean
and Geometry/Etale/Cohomology/DeckAction.lean. -/
import Mathlib
import PaperIII.ArchiveSchemeCohomologyIso

/-! Actual extension-field spectrum and geometric pullback
automorphisms. Retain the variance and both projection identities.
These are scheme morphisms, not proxies for smooth proper cohomology. -/
open CategoryTheory Limits
namespace AlgebraicGeometry
namespace GroupScheme
universe u
noncomputable section
variable (K : Type u) [Field K] (E : Type u) [Field E] [Algebra K E]

def fieldPoint : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E)))

def fieldPointMap (g : E ≃ₐ[K] E) : fieldPoint K E ⟶ fieldPoint K E :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) =
        Spec.map (CommRingCat.ofHom (algebraMap K E))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact g.commutes r)

@[simp] theorem fieldPointMap_one : fieldPointMap K E 1 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (1 : E ≃ₐ[K] E).toRingHom) = 𝟙 _
  exact Spec.map_id _

theorem fieldPointMap_mul (g h : E ≃ₐ[K] E) :
    fieldPointMap K E (g * h) = fieldPointMap K E g ≫ fieldPointMap K E h := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
end
end GroupScheme

namespace Scheme
open GroupScheme
universe u
noncomputable section

section Galois
variable (K E : Type u) [Field K] [Field E] [Algebra K E]

def fieldPointGaloisAut : (E ≃ₐ[K] E) →* (Aut (fieldPoint K E))ᵐᵒᵖ where
  toFun σ := MulOpposite.op
    (CategoryTheory.Aut.of
      { hom := fieldPointMap K E σ
        inv := fieldPointMap K E σ⁻¹
        hom_inv_id := by rw [← fieldPointMap_mul]; simp
        inv_hom_id := by rw [← fieldPointMap_mul]; simp })
  map_one' := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact fieldPointMap_one K E
  map_mul' σ τ := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact fieldPointMap_mul K E σ τ

theorem fieldPointGaloisAut_hom (σ : E ≃ₐ[K] E) :
    (fieldPointGaloisAut K E σ).unop.asIso.hom = fieldPointMap K E σ := rfl

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))

def fieldBaseChangeGaloisAut :
    (E ≃ₐ[K] E) →* (Aut (pullback (fieldPoint K E).hom p))ᵐᵒᵖ :=
  (MonoidHom.op ((Over.pullback p ⋙ Over.forget X).mapAut (fieldPoint K E))).comp
    (fieldPointGaloisAut K E)

@[simp] theorem fieldBaseChangeGaloisAut_fst (σ : E ≃ₐ[K] E) :
    (fieldBaseChangeGaloisAut K E p σ).unop.asIso.hom ≫ pullback.fst (fieldPoint K E).hom p =
      pullback.fst (fieldPoint K E).hom p ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  change ((Over.pullback p).map (fieldPointMap K E σ)).left ≫
    pullback.fst (fieldPoint K E).hom p = _
  simp only [Over.pullback_map_left, pullback.lift_fst]
  rfl

@[simp] theorem fieldBaseChangeGaloisAut_snd (σ : E ≃ₐ[K] E) :
    (fieldBaseChangeGaloisAut K E p σ).unop.asIso.hom ≫ pullback.snd (fieldPoint K E).hom p =
      pullback.snd (fieldPoint K E).hom p := by
  change ((Over.pullback p).map (fieldPointMap K E σ)).left ≫
    pullback.snd (fieldPoint K E).hom p = _
  simp only [Over.pullback_map_left, pullback.lift_snd]
end Galois

section Deck
variable {X Y B : Scheme.{u}} (p : X ⟶ B) (q : Y ⟶ B)

def baseChangedIso (f : X ≅ X) (hf : f.hom ≫ p = p) :
    pullback q p ≅ pullback q p := by
  have hfi : f.inv ≫ p = p := by
    calc
      f.inv ≫ p = f.inv ≫ (f.hom ≫ p) := by rw [hf]
      _ = (f.inv ≫ f.hom) ≫ p := by rw [Category.assoc]
      _ = p := by simp
  refine
    { hom := pullback.lift (pullback.fst q p) (pullback.snd q p ≫ f.hom) ?_
      inv := pullback.lift (pullback.fst q p) (pullback.snd q p ≫ f.inv) ?_
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · simpa [Category.assoc, hf] using (pullback.condition (f := q) (g := p))
  · simpa [Category.assoc, hfi] using (pullback.condition (f := q) (g := p))
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        f.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        f.inv_hom_id, Category.comp_id, Category.id_comp]

@[simp] theorem baseChangedIso_fst (f : X ≅ X) (hf : f.hom ≫ p = p) :
    (baseChangedIso p q f hf).hom ≫ pullback.fst q p = pullback.fst q p := by
  simp only [baseChangedIso, pullback.lift_fst]

@[simp] theorem baseChangedIso_snd (f : X ≅ X) (hf : f.hom ≫ p = p) :
    (baseChangedIso p q f hf).hom ≫ pullback.snd q p =
      pullback.snd q p ≫ f.hom := by
  simp only [baseChangedIso, pullback.lift_snd]
end Deck

variable (K E : Type u) [Field K] [Field E] [Algebra K E]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))

theorem baseChangedIso_comm_fieldBaseChangeGaloisAut
    (f : X ≅ X) (hf : f.hom ≫ p = p) (σ : E ≃ₐ[K] E) :
    (baseChangedIso p (fieldPoint K E).hom f hf).hom ≫
        (fieldBaseChangeGaloisAut K E p σ).unop.asIso.hom =
      (fieldBaseChangeGaloisAut K E p σ).unop.asIso.hom ≫
        (baseChangedIso p (fieldPoint K E).hom f hf).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, fieldBaseChangeGaloisAut_fst,
      baseChangedIso_fst]
    exact (Category.assoc _ _ _).symm.trans (congrArg
      (fun g => g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
      (baseChangedIso_fst p (fieldPoint K E).hom f hf))
  · simp only [Category.assoc, fieldBaseChangeGaloisAut_snd,
      baseChangedIso_snd]
    simp only [← Category.assoc, fieldBaseChangeGaloisAut_snd]
end
end Scheme
end AlgebraicGeometry
