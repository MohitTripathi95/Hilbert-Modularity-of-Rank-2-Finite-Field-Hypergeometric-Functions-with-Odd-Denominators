import PaperIII.ActualEulerOpenDeck
import PaperIII.Manuscript16Parameters

/-! The actual unshifted Euler equation for every numerator m.
Transport the verified open deck construction to the general equation,
without introducing a second numerator power in the deck character.
The relative smooth proper model and motivic comparison are separate. -/
namespace PaperIII.ActualEulerGeneralDeck
open Polynomial AlgebraicGeometry CategoryTheory
open scoped TensorProduct
noncomputable section
variable {K : Type*} [Field K] (N m : ℕ) (t : K)

abbrev eulerPolynomial := Manuscript16Parameters.eulerEquation N m t
abbrev RootRing := AdjoinRoot (eulerPolynomial N m t)

abbrev openRootRing :=
  Localization.Away (algebraMap K[X] (RootRing N m t) (ArchiveEulerScheme.branchProduct t))

def branchFreeScheme : Scheme :=
  Spec (CommRingCat.of (openRootRing N m t))

theorem root_equation :
    (AdjoinRoot.root (eulerPolynomial N m t))^N =
      algebraMap K[X] (RootRing N m t) (Manuscript16Parameters.radicand N m t) := by
  have h := AdjoinRoot.eval₂_root (eulerPolynomial N m t)
  change Polynomial.eval₂ (AdjoinRoot.of (eulerPolynomial N m t))
    (AdjoinRoot.root (eulerPolynomial N m t))
    (Polynomial.X^N-Polynomial.C (Manuscript16Parameters.radicand N m t)) = 0 at h
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

def scale (z : rootsOfUnity N K) : RootRing N m t :=
  AdjoinRoot.of (eulerPolynomial N m t) (C ((z : Kˣ) : K))

theorem scale_pow (z : rootsOfUnity N K) : scale N m t z ^ N = 1 := by
  have hz : ((z : Kˣ) : K)^N = 1 :=
    (mem_rootsOfUnity' N (z : Kˣ)).mp z.property
  unfold scale
  rw [← map_pow, ← map_pow, hz, map_one, map_one]

theorem scaledRoot_satisfies (z : rootsOfUnity N K) :
    (eulerPolynomial N m t).eval₂ (AdjoinRoot.of (eulerPolynomial N m t))
      (scale N m t z * AdjoinRoot.root (eulerPolynomial N m t)) = 0 := by
  change Polynomial.eval₂ (AdjoinRoot.of (eulerPolynomial N m t))
    (scale N m t z * AdjoinRoot.root (eulerPolynomial N m t))
    (Polynomial.X^N - Polynomial.C (Manuscript16Parameters.radicand N m t)) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, mul_pow, scale_pow, one_mul]
  exact sub_eq_zero.mpr (root_equation N m t)

def rootDeck (z : rootsOfUnity N K) : RootRing N m t →+* RootRing N m t :=
  AdjoinRoot.lift (AdjoinRoot.of (eulerPolynomial N m t)) _ (scaledRoot_satisfies N m t z)

@[simp] theorem rootDeck_of (z : rootsOfUnity N K) (a : K[X]) :
    rootDeck N m t z (AdjoinRoot.of (eulerPolynomial N m t) a) =
      AdjoinRoot.of (eulerPolynomial N m t) a := by
  exact AdjoinRoot.lift_of (scaledRoot_satisfies N m t z)

@[simp] theorem rootDeck_root (z : rootsOfUnity N K) :
    rootDeck N m t z (AdjoinRoot.root (eulerPolynomial N m t)) =
      scale N m t z * AdjoinRoot.root (eulerPolynomial N m t) := by
  exact AdjoinRoot.lift_root (scaledRoot_satisfies N m t z)

theorem rootDeck_one : rootDeck N m t (1 : rootsOfUnity N K) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of, RingHom.id_apply]
  · rw [rootDeck_root, RingHom.id_apply]
    simp [scale]

theorem rootDeck_comp (z w : rootsOfUnity N K) :
    (rootDeck N m t z).comp (rootDeck N m t w) = rootDeck N m t (z*w) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of]
  · simp only [RingHom.comp_apply, rootDeck_root, map_mul, scale, rootDeck_of,
      Subgroup.coe_mul, Units.val_mul, map_mul]
    ring

abbrev denominator : RootRing N m t :=
  algebraMap K[X] (RootRing N m t) (ArchiveEulerScheme.branchProduct t)

theorem rootDeck_denominator (z : rootsOfUnity N K) :
    rootDeck N m t z (denominator N m t) = denominator N m t :=
  rootDeck_of N m t z (ArchiveEulerScheme.branchProduct t)

def openDeck (z : rootsOfUnity N K) : openRootRing N m t →+* openRootRing N m t :=
  IsLocalization.Away.lift (denominator N m t)
    (g := (algebraMap (RootRing N m t) (openRootRing N m t)).comp (rootDeck N m t z))
    (by
      rw [RingHom.comp_apply, rootDeck_denominator]
      exact IsLocalization.Away.algebraMap_isUnit (denominator N m t))

@[simp] theorem openDeck_base (z : rootsOfUnity N K) (a : RootRing N m t) :
    openDeck N m t z (algebraMap (RootRing N m t) (openRootRing N m t) a) =
      algebraMap (RootRing N m t) (openRootRing N m t) (rootDeck N m t z a) := by
  unfold openDeck
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem openDeck_one : openDeck N m t (1 : rootsOfUnity N K) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m t))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, openDeck_base, rootDeck_one, RingHom.id_apply]

theorem openDeck_comp (z w : rootsOfUnity N K) :
    (openDeck N m t z).comp (openDeck N m t w) = openDeck N m t (z*w) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m t))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, openDeck_base]
  have h := RingHom.congr_fun (rootDeck_comp N m t z w) a
  exact congrArg (algebraMap (RootRing N m t) (openRootRing N m t)) h

def openDeckMap (z : rootsOfUnity N K) :
    branchFreeScheme N m t ⟶ branchFreeScheme N m t :=
  Spec.map (CommRingCat.ofHom (openDeck N m t z))

theorem openDeckMap_one : openDeckMap N m t (1 : rootsOfUnity N K) = 𝟙 _ := by
  unfold openDeckMap
  rw [openDeck_one]
  exact Spec.map_id _

theorem openDeckMap_mul (z w : rootsOfUnity N K) :
    openDeckMap N m t (z*w) = openDeckMap N m t z ≫ openDeckMap N m t w := by
  change Spec.map (CommRingCat.ofHom (openDeck N m t (z*w))) =
    Spec.map (CommRingCat.ofHom (openDeck N m t z)) ≫
      Spec.map (CommRingCat.ofHom (openDeck N m t w))
  calc
    _ = Spec.map (CommRingCat.ofHom ((openDeck N m t z).comp (openDeck N m t w))) :=
      congrArg (fun f : openRootRing N m t →+* openRootRing N m t =>
        Spec.map (CommRingCat.ofHom f)) (openDeck_comp N m t z w).symm
    _ = _ := Spec.map_comp (CommRingCat.ofHom (openDeck N m t w))
      (CommRingCat.ofHom (openDeck N m t z))

def openDeckAut :
    rootsOfUnity N K →* (Aut (branchFreeScheme N m t))ᵐᵒᵖ where
  toFun z := MulOpposite.op
    (CategoryTheory.Aut.of
      { hom := openDeckMap N m t z
        inv := openDeckMap N m t z⁻¹
        hom_inv_id := by rw [← openDeckMap_mul]; simp [openDeckMap_one]
        inv_hom_id := by rw [← openDeckMap_mul]; simp [openDeckMap_one] })
  map_one' := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact openDeckMap_one N m t
  map_mul' z w := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact openDeckMap_mul N m t z w

variable (ell : ℕ) [Fact ell.Prime]

def deckRationalH1 :
    Representation ℚ_[ell] (rootsOfUnity N K)
      ((branchFreeScheme N m t).RationalEllAdicCohomology ell 1) :=
  ((branchFreeScheme N m t).rationalEllAdicCohomologyAutRepresentation ell 1).comp
    (openDeckAut N m t)

variable (L : Type*) [Field L] [Algebra ℚ_[ell] L]

def deckCoefficientH1 :
    Representation L (rootsOfUnity N K)
      ((L ⊗[ℚ_[ell]] (branchFreeScheme N m t).RationalEllAdicCohomology ell 1)) where
  toFun z := (deckRationalH1 N m t ell z).baseChange L
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' z w := by rw [map_mul, LinearMap.baseChange_mul]

variable [Fintype (rootsOfUnity N K)]

def characterSpace (χ : rootsOfUnity N K →* Lˣ) :
    Submodule L ((L ⊗[ℚ_[ell]] (branchFreeScheme N m t).RationalEllAdicCohomology ell 1)) :=
  (ArchivePrimitiveProjectors.characterProjector χ (deckCoefficientH1 N m t ell L)).range

theorem mem_characterSpace (χ : rootsOfUnity N K →* Lˣ)
    (hcard : (Fintype.card (rootsOfUnity N K) : L) ≠ 0)
    (v : (L ⊗[ℚ_[ell]] (branchFreeScheme N m t).RationalEllAdicCohomology ell 1)) :
    v ∈ characterSpace N m t ell L χ ↔
      ∀ z, deckCoefficientH1 N m t ell L z v = (χ z : L) • v :=
  ArchivePrimitiveProjectors.projector_range_iff χ (deckCoefficientH1 N m t ell L) hcard v

end
end PaperIII.ActualEulerGeneralDeck
