import PaperIII.EulerArithmeticFrobeniusRoot
import PaperIII.EulerCharacterCohomologyAction

/-! The coefficient Frobenius on the actual branch-free Euler scheme.
For geometric coefficient Frobenius take the inverse automorphism.
The trace identity concerns open-scheme cohomology; the proper model
and its Lefschetz comparison are further obligations. -/
namespace PaperIII.EulerOpenFrobenius
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerPrimitiveFrobenius EulerCharacterCohomologyAction
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] (N m : ℕ) (t : F)

theorem coefficient_inverse (σ : Ω ≃ₐ[F] Ω) :
    (rootCoefficientMap F Ω N m t σ.symm).comp (rootCoefficientMap F Ω N m t σ) =
      RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,rootCoefficient_of,RingHom.id_apply]
    have hi : (a.map σ.toRingHom).map σ.symm.toRingHom = a := by
      ext i
      rw [Polynomial.coeff_map,Polynomial.coeff_map]
      exact σ.symm_apply_apply _
    rw [hi]
  · simp only [RingHom.comp_apply,rootCoefficient_root,RingHom.id_apply]

theorem denominator_fixed (σ : Ω ≃ₐ[F] Ω) :
    rootCoefficientMap F Ω N m t σ (denominator N m (algebraMap F Ω t)) =
      denominator N m (algebraMap F Ω t) := by
  have h := rootCoefficient_of F Ω N m t σ (ArchiveEulerScheme.branchProduct (algebraMap F Ω t))
  have hf : (ArchiveEulerScheme.branchProduct (algebraMap F Ω t)).map σ.toRingHom =
      ArchiveEulerScheme.branchProduct (algebraMap F Ω t) := by
    simp [ArchiveEulerScheme.branchProduct, σ.commutes]
  rw [hf] at h
  exact h

def openCoefficientMap (σ : Ω ≃ₐ[F] Ω) :
    openRootRing N m (algebraMap F Ω t) →+* openRootRing N m (algebraMap F Ω t) :=
  IsLocalization.Away.lift (denominator N m (algebraMap F Ω t))
    (g := (algebraMap (RootRing N m (algebraMap F Ω t))
      (openRootRing N m (algebraMap F Ω t))).comp (rootCoefficientMap F Ω N m t σ))
    (by
      rw [RingHom.comp_apply,denominator_fixed]
      exact IsLocalization.Away.algebraMap_isUnit (denominator N m (algebraMap F Ω t)))

theorem openCoefficient_base (σ : Ω ≃ₐ[F] Ω) (x : RootRing N m (algebraMap F Ω t)) :
    openCoefficientMap F Ω N m t σ
      (algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t)) x) =
    algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t))
      (rootCoefficientMap F Ω N m t σ x) := by
  unfold openCoefficientMap
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem openCoefficient_inverse (σ : Ω ≃ₐ[F] Ω) :
    (openCoefficientMap F Ω N m t σ.symm).comp (openCoefficientMap F Ω N m t σ) =
      RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m (algebraMap F Ω t)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, openCoefficient_base, RingHom.id_apply]
  exact congrArg (algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t)))
    (RingHom.congr_fun (coefficient_inverse F Ω N m t σ) x)

theorem openCoefficient_deck (σ : Ω ≃ₐ[F] Ω) (z : rootsOfUnity N Ω)
    (hz : σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)) :
    (openCoefficientMap F Ω N m t σ).comp (openDeck N m (algebraMap F Ω t) z) =
      (openDeck N m (algebraMap F Ω t) z).comp (openCoefficientMap F Ω N m t σ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m (algebraMap F Ω t)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, openCoefficient_base, openDeck_base]
  exact congrArg (algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t)))
    (RingHom.congr_fun (rootCoefficient_deck F Ω N m t σ z hz) x)

theorem spec_comp {A : Type*} [CommRing A] (f g : A →+* A) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom (f.comp g)) :=
  (Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)).symm

theorem spec_inverse (σ : Ω ≃ₐ[F] Ω) :
    Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ.symm)) ≫
      Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) = 𝟙 _ := by
  rw [spec_comp,openCoefficient_inverse]
  exact Spec.map_id _

def openCoefficientAut (σ : Ω ≃ₐ[F] Ω) :
    (Aut (branchFreeScheme N m (algebraMap F Ω t)))ᵐᵒᵖ :=
  MulOpposite.op (CategoryTheory.Aut.of
    { hom := Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ))
      inv := Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ.symm))
      hom_inv_id := by
        have h := spec_inverse F Ω N m t σ.symm
        simpa only [AlgEquiv.symm_symm, branchFreeScheme] using h
      inv_hom_id := spec_inverse F Ω N m t σ })

def centralizingAut (σ : Ω ≃ₐ[F] Ω)
    (hfix : ∀ z : rootsOfUnity N Ω, σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)) :
    DeckCentralizer (branchFreeScheme N m (algebraMap F Ω t))
      (openDeckAut N m (algebraMap F Ω t)) := by
  refine ⟨openCoefficientAut F Ω N m t σ,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨z,rfl⟩
  apply MulOpposite.unop_injective
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  change Spec.map (CommRingCat.ofHom (openDeck N m (algebraMap F Ω t) z)) ≫
      Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) =
    Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) ≫
      Spec.map (CommRingCat.ofHom (openDeck N m (algebraMap F Ω t) z))
  rw [spec_comp,spec_comp,openCoefficient_deck F Ω N m t σ z (hfix z)]

variable [Fintype F]

def geometricCoefficient (F : Type*) [Field F] [Fintype F] :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F)).symm

theorem geometricCoefficient_fixed (hsplit : N ∣ Fintype.card F - 1)
    (z : rootsOfUnity N (AlgebraicClosure F)) :
    geometricCoefficient F ((z : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) =
      ((z : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F)
  let x := ((z : (AlgebraicClosure F)ˣ) : AlgebraicClosure F)
  have hx : x^N = 1 := (mem_rootsOfUnity' N (z : (AlgebraicClosure F)ˣ)).mp z.property
  have hσ : σ x = x := by
    change x ^ Fintype.card F = x
    obtain ⟨a,ha⟩ := hsplit
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    have hq : Fintype.card F = N*a+1 := by omega
    rw [hq,pow_succ,pow_mul,hx,one_pow,one_mul]
  change σ.symm x = x
  exact (congrArg σ.symm hσ).symm.trans (σ.symm_apply_apply x)

def geometricOpenFrobenius (hsplit : N ∣ Fintype.card F - 1) :
    DeckCentralizer (branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t))
      (openDeckAut N m (algebraMap F (AlgebraicClosure F) t)) :=
  centralizingAut F (AlgebraicClosure F) N m t (geometricCoefficient F)
    (geometricCoefficient_fixed F N hsplit)

theorem open_frobenius_character_trace
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N (AlgebraicClosure F))]
    [FiniteDimensional L (CoefficientH1
      (branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t)) ell L)]
    (chi : rootsOfUnity N (AlgebraicClosure F) →* Lˣ)
    (hcard : (Fintype.card (rootsOfUnity N (AlgebraicClosure F)) : L) ≠ 0)
    (hsplit : N ∣ Fintype.card F - 1) :
    let X := branchFreeScheme N m (algebraMap F (AlgebraicClosure F) t)
    let deck := openDeckAut N m (algebraMap F (AlgebraicClosure F) t)
    let a := geometricOpenFrobenius F N m t hsplit
    LinearMap.trace L (EulerPrimitiveFrobenius.characterSpace X ell L deck chi)
      (characterRepresentation X ell L deck chi hcard a) =
      (Fintype.card (rootsOfUnity N (AlgebraicClosure F)) : L)⁻¹ *
        ∑ z, (chi z : L)⁻¹ * LinearMap.trace L (CoefficientH1 X ell L)
          ((coefficientAutH1 X ell L a).comp (deckH1 X ell L deck z)) := by
  exact character_representation_trace _ ell L _ chi hcard (geometricOpenFrobenius F N m t hsplit)

end
end PaperIII.EulerOpenFrobenius
