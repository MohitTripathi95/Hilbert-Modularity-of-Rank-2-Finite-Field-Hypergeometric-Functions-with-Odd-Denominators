import PaperIII.ArchiveEulerCohomology
import PaperIII.ArchiveCohomologyGaloisAction
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Construct the actual root-of-unity deck action on the existing
m=1 Euler affine quotient and branch-free localization, then apply
contravariant scheme cohomology and the existing character projector.
This is open-curve cohomology, not the smooth proper primitive motive.
No dimension or Frobenius comparison is inferred from this construction. -/
namespace PaperIII.ActualEulerOpenDeck
open Polynomial AlgebraicGeometry CategoryTheory ArchiveEulerScheme
open scoped TensorProduct
noncomputable section
variable {K : Type*} [Field K] (N : ℕ) (t : K)

def scale (z : rootsOfUnity N K) : RootRing N t :=
  AdjoinRoot.of (eulerPolynomial N t) (C ((z : Kˣ) : K))

theorem scale_pow (z : rootsOfUnity N K) : scale N t z ^ N = 1 := by
  have hz : ((z : Kˣ) : K)^N = 1 :=
    (mem_rootsOfUnity' N (z : Kˣ)).mp z.property
  unfold scale
  rw [← map_pow, ← map_pow, hz, map_one, map_one]

theorem scaledRoot_satisfies (z : rootsOfUnity N K) :
    (eulerPolynomial N t).eval₂ (AdjoinRoot.of (eulerPolynomial N t))
      (scale N t z * AdjoinRoot.root (eulerPolynomial N t)) = 0 := by
  change Polynomial.eval₂ (AdjoinRoot.of (eulerPolynomial N t))
    (scale N t z * AdjoinRoot.root (eulerPolynomial N t))
    (Polynomial.X^N - Polynomial.C (branchPolynomial N t)) = 0
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, mul_pow, scale_pow, one_mul]
  exact sub_eq_zero.mpr (root_equation N t)

def rootDeck (z : rootsOfUnity N K) : RootRing N t →+* RootRing N t :=
  AdjoinRoot.lift (AdjoinRoot.of (eulerPolynomial N t)) _ (scaledRoot_satisfies N t z)

@[simp] theorem rootDeck_of (z : rootsOfUnity N K) (a : K[X]) :
    rootDeck N t z (AdjoinRoot.of (eulerPolynomial N t) a) =
      AdjoinRoot.of (eulerPolynomial N t) a := by
  exact AdjoinRoot.lift_of (scaledRoot_satisfies N t z)

@[simp] theorem rootDeck_root (z : rootsOfUnity N K) :
    rootDeck N t z (AdjoinRoot.root (eulerPolynomial N t)) =
      scale N t z * AdjoinRoot.root (eulerPolynomial N t) := by
  exact AdjoinRoot.lift_root (scaledRoot_satisfies N t z)

theorem rootDeck_one : rootDeck N t (1 : rootsOfUnity N K) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of, RingHom.id_apply]
  · rw [rootDeck_root, RingHom.id_apply]
    simp [scale]

theorem rootDeck_comp (z w : rootsOfUnity N K) :
    (rootDeck N t z).comp (rootDeck N t w) = rootDeck N t (z*w) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of]
  · simp only [RingHom.comp_apply, rootDeck_root, map_mul, scale, rootDeck_of,
      Subgroup.coe_mul, Units.val_mul, map_mul]
    ring

abbrev denominator : RootRing N t :=
  algebraMap K[X] (RootRing N t) (branchProduct t)

theorem rootDeck_denominator (z : rootsOfUnity N K) :
    rootDeck N t z (denominator N t) = denominator N t :=
  rootDeck_of N t z (branchProduct t)

def openDeck (z : rootsOfUnity N K) : openRootRing N t →+* openRootRing N t :=
  IsLocalization.Away.lift (denominator N t)
    (g := (algebraMap (RootRing N t) (openRootRing N t)).comp (rootDeck N t z))
    (by
      rw [RingHom.comp_apply, rootDeck_denominator]
      exact IsLocalization.Away.algebraMap_isUnit (denominator N t))

@[simp] theorem openDeck_base (z : rootsOfUnity N K) (a : RootRing N t) :
    openDeck N t z (algebraMap (RootRing N t) (openRootRing N t) a) =
      algebraMap (RootRing N t) (openRootRing N t) (rootDeck N t z a) := by
  unfold openDeck
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem openDeck_one : openDeck N t (1 : rootsOfUnity N K) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N t))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, openDeck_base, rootDeck_one, RingHom.id_apply]

theorem openDeck_comp (z w : rootsOfUnity N K) :
    (openDeck N t z).comp (openDeck N t w) = openDeck N t (z*w) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N t))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, openDeck_base]
  have h := RingHom.congr_fun (rootDeck_comp N t z w) a
  exact congrArg (algebraMap (RootRing N t) (openRootRing N t)) h

def openDeckMap (z : rootsOfUnity N K) :
    branchFreeScheme N t ⟶ branchFreeScheme N t :=
  Spec.map (CommRingCat.ofHom (openDeck N t z))

theorem openDeckMap_one : openDeckMap N t (1 : rootsOfUnity N K) = 𝟙 _ := by
  unfold openDeckMap
  rw [openDeck_one]
  exact Spec.map_id _

theorem openDeckMap_mul (z w : rootsOfUnity N K) :
    openDeckMap N t (z*w) = openDeckMap N t z ≫ openDeckMap N t w := by
  change Spec.map (CommRingCat.ofHom (openDeck N t (z*w))) =
    Spec.map (CommRingCat.ofHom (openDeck N t z)) ≫
      Spec.map (CommRingCat.ofHom (openDeck N t w))
  calc
    _ = Spec.map (CommRingCat.ofHom ((openDeck N t z).comp (openDeck N t w))) :=
      congrArg (fun f : openRootRing N t →+* openRootRing N t =>
        Spec.map (CommRingCat.ofHom f)) (openDeck_comp N t z w).symm
    _ = _ := Spec.map_comp (CommRingCat.ofHom (openDeck N t w))
      (CommRingCat.ofHom (openDeck N t z))

def openDeckAut :
    rootsOfUnity N K →* (Aut (branchFreeScheme N t))ᵐᵒᵖ where
  toFun z := MulOpposite.op
    (CategoryTheory.Aut.of
      { hom := openDeckMap N t z
        inv := openDeckMap N t z⁻¹
        hom_inv_id := by rw [← openDeckMap_mul]; simp [openDeckMap_one]
        inv_hom_id := by rw [← openDeckMap_mul]; simp [openDeckMap_one] })
  map_one' := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact openDeckMap_one N t
  map_mul' z w := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact openDeckMap_mul N t z w

variable (ell : ℕ) [Fact ell.Prime]

def deckRationalH1 :
    Representation ℚ_[ell] (rootsOfUnity N K)
      (ArchiveEulerCohomology.EulerRationalH N t ell 1) :=
  ((branchFreeScheme N t).rationalEllAdicCohomologyAutRepresentation ell 1).comp
    (openDeckAut N t)

variable (L : Type*) [Field L] [Algebra ℚ_[ell] L]

def deckCoefficientH1 :
    Representation L (rootsOfUnity N K)
      (ArchiveEulerCohomology.EulerCoefficientH N t ell L 1) where
  toFun z := (deckRationalH1 N t ell z).baseChange L
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' z w := by rw [map_mul, LinearMap.baseChange_mul]

variable [Fintype (rootsOfUnity N K)]

def characterSpace (χ : rootsOfUnity N K →* Lˣ) :
    Submodule L (ArchiveEulerCohomology.EulerCoefficientH N t ell L 1) :=
  (ArchivePrimitiveProjectors.characterProjector χ (deckCoefficientH1 N t ell L)).range

theorem mem_characterSpace (χ : rootsOfUnity N K →* Lˣ)
    (hcard : (Fintype.card (rootsOfUnity N K) : L) ≠ 0)
    (v : ArchiveEulerCohomology.EulerCoefficientH N t ell L 1) :
    v ∈ characterSpace N t ell L χ ↔
      ∀ z, deckCoefficientH1 N t ell L z v = (χ z : L) • v :=
  ArchivePrimitiveProjectors.projector_range_iff χ (deckCoefficientH1 N t ell L) hcard v

end
end PaperIII.ActualEulerOpenDeck
