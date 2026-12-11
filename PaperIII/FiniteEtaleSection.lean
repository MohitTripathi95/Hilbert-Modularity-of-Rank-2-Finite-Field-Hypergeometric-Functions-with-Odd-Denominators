import PaperIII.SectionStalkGroup
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! The actual finite-etale category and fibre automorphism group.
Construct the section map on this group, not an abstract named
fundamental group. The profinite topology and equivalence of lisse
sheaves with continuous representations still require verification. -/
namespace PaperIII.FiniteEtaleSection
open CategoryTheory AlgebraicGeometry SectionStalkGroup
noncomputable section
universe u
variable (U : Scheme.{u}) (K Ω : Type u)
  [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (ξ : Spec (CommRingCat.of K) ⟶ U)

def finiteProperty : ObjectProperty U.Etale := fun Y => IsFinite Y.hom

abbrev FiniteEtale := (finiteProperty U).FullSubcategory

def fibre : FiniteEtale U ⥤ Type u :=
  (finiteProperty U).ι ⋙ smallEtaleFiber U K Ω ξ

def fibreEnd (σ : Ω ≃ₐ[K] Ω) :
    fibre U K Ω ξ ⟶ fibre U K Ω ξ :=
  Functor.whiskerLeft (finiteProperty U).ι (smallEtaleFiberEnd U K Ω ξ σ)

theorem fibreEnd_one :
    fibreEnd U K Ω ξ (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  unfold fibreEnd
  rw [smallEtaleFiberEnd_one]
  rfl

theorem fibreEnd_mul (σ τ : Ω ≃ₐ[K] Ω) :
    fibreEnd U K Ω ξ (σ*τ) = fibreEnd U K Ω ξ τ ≫ fibreEnd U K Ω ξ σ := by
  unfold fibreEnd
  rw [smallEtaleFiberEnd_mul]
  rfl

/-- The algebraic section homomorphism to the group of automorphisms
of the geometric fibre functor on finite étale covers. -/
def sectionHom : (Ω ≃ₐ[K] Ω) →* Aut (fibre U K Ω ξ) where
  toFun σ :=
    (CategoryTheory.Aut.of
      { hom := fibreEnd U K Ω ξ σ
        inv := fibreEnd U K Ω ξ σ⁻¹
        hom_inv_id := by rw [← fibreEnd_mul,inv_mul_cancel,fibreEnd_one]
        inv_hom_id := by rw [← fibreEnd_mul,mul_inv_cancel,fibreEnd_one] })
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact fibreEnd_one U K Ω ξ
  map_mul' σ τ := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact fibreEnd_mul U K Ω ξ σ τ

end
end PaperIII.FiniteEtaleSection
