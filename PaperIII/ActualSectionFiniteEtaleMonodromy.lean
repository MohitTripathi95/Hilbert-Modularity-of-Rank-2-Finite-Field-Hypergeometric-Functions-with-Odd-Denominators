import PaperIII.SectionStalkGroup
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Endomorphism

/-! Restrict the actual section-induced small-étale fibre action to
the full category of finite étale schemes, and exhibit the resulting
homomorphism to the automorphism group of that fibre functor.
Identification with lisse adic sheaves is a further theorem. -/
namespace PaperIII.ActualSectionFiniteEtaleMonodromy
open CategoryTheory AlgebraicGeometry
open SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable (U : Scheme.{u}) (K Ω : Type u)
  [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (ξ : Spec (CommRingCat.of K) ⟶ U)

def finiteEtaleObjects : ObjectProperty U.Etale :=
  fun Y => IsFinite Y.hom

abbrev FiniteEtale := (finiteEtaleObjects U).FullSubcategory

def finiteEtaleFiber : FiniteEtale U ⥤ Type u :=
  (finiteEtaleObjects U).ι ⋙ smallEtaleFiber U K Ω ξ

def finiteEtaleFiberEnd (σ : Ω ≃ₐ[K] Ω) :
    finiteEtaleFiber U K Ω ξ ⟶ finiteEtaleFiber U K Ω ξ :=
  Functor.whiskerLeft (finiteEtaleObjects U).ι (smallEtaleFiberEnd U K Ω ξ σ)

theorem finiteEtaleFiberEnd_one :
    finiteEtaleFiberEnd U K Ω ξ (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  unfold finiteEtaleFiberEnd
  rw [smallEtaleFiberEnd_one]
  rfl

theorem finiteEtaleFiberEnd_mul (σ τ : Ω ≃ₐ[K] Ω) :
    finiteEtaleFiberEnd U K Ω ξ (σ * τ) =
      finiteEtaleFiberEnd U K Ω ξ τ ≫ finiteEtaleFiberEnd U K Ω ξ σ := by
  unfold finiteEtaleFiberEnd
  rw [smallEtaleFiberEnd_mul]
  rfl

def finiteEtaleFiberIso (σ : Ω ≃ₐ[K] Ω) :
    finiteEtaleFiber U K Ω ξ ≅ finiteEtaleFiber U K Ω ξ where
  hom := finiteEtaleFiberEnd U K Ω ξ σ
  inv := finiteEtaleFiberEnd U K Ω ξ σ⁻¹
  hom_inv_id := by
    rw [← finiteEtaleFiberEnd_mul, inv_mul_cancel, finiteEtaleFiberEnd_one]
  inv_hom_id := by
    rw [← finiteEtaleFiberEnd_mul, mul_inv_cancel, finiteEtaleFiberEnd_one]

def sectionFiniteEtaleMonodromy :
    (Ω ≃ₐ[K] Ω) →* Aut (finiteEtaleFiber U K Ω ξ) where
  toFun σ := Aut.of (finiteEtaleFiberIso U K Ω ξ σ)
  map_one' := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    exact finiteEtaleFiberEnd_one U K Ω ξ
  map_mul' σ τ := by
    apply Aut.isoEquiv.injective
    apply Iso.ext
    exact finiteEtaleFiberEnd_mul U K Ω ξ σ τ

theorem monodromy_on_finite_object (σ : Ω ≃ₐ[K] Ω) (Y : FiniteEtale U) :
    (sectionFiniteEtaleMonodromy U K Ω ξ σ).asIso.hom.app Y =
      (smallEtaleFiberEnd U K Ω ξ σ).app Y.obj := rfl

end
end PaperIII.ActualSectionFiniteEtaleMonodromy
