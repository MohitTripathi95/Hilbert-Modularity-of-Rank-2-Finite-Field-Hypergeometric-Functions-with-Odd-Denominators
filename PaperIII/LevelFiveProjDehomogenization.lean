import PaperIII.LevelFiveProjStandardCharts
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual degree-zero chart dehomogenization, using the full
localization universal property. Construct the polynomial map by the
coordinate ratio and prove a left inverse. The opposite inverse,
transition compatibility and global Proj comparison remain separate. -/
namespace PaperIII.LevelFiveProjDehomogenization
open Polynomial AlgebraicGeometry
open LevelFiveProjStandardCharts
noncomputable section
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

def binaryDehom (i : Fin 2) : BinaryRing K →+* K[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C : K →+* K[X])
    (fun j => if j = i then 1 else X)

theorem binary_dehom_denominator (i : Fin 2) :
    binaryDehom K i (MvPolynomial.X i) = 1 := by
  simp [binaryDehom]

theorem binary_dehom_other (i j : Fin 2) (h : j ≠ i) :
    binaryDehom K i (MvPolynomial.X j) = X := by
  simp [binaryDehom,h]

theorem dehomUnit (i : Fin 2) :
    IsUnit (binaryDehom K i (MvPolynomial.X i)) := by
  rw [binary_dehom_denominator]
  exact isUnit_one

def dehomMap (i : Fin 2) : AwayChart K i →+* K[X] :=
  (Localization.awayLift (binaryDehom K i) (MvPolynomial.X i) (dehomUnit K i)).comp
    (algebraMap (AwayChart K i) (Localization.Away (MvPolynomial.X i : BinaryRing K)))

theorem dehom_fraction (i : Fin 2) (n : ℕ) (a : BinaryRing K)
    (ha : a ∈ grade K (n • (1 : ℕ))) :
    dehomMap K i (HomogeneousLocalization.Away.mk (grade K)
      (coordinate_homogeneous K i) n a ha) = binaryDehom K i a := by
  unfold dehomMap
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  have h : binaryDehom K i (MvPolynomial.X i) * (1 : K[X]) = 1 := by
    rw [binary_dehom_denominator,mul_one]
  simpa only [one_pow,mul_one] using
    (Localization.awayLift_mk (binaryDehom K i) (MvPolynomial.X i) a 1 h n)

theorem dehom_ratio (i j : Fin 2) (h : j ≠ i) :
    dehomMap K i (coordinateRatio K i j) = X := by
  have ha : (MvPolynomial.X j : BinaryRing K) ∈ grade K (1 • (1 : ℕ)) := by
    simpa using coordinate_homogeneous K j
  have hr : coordinateRatio K i j = HomogeneousLocalization.Away.mk (grade K)
      (coordinate_homogeneous K i) 1 (MvPolynomial.X j) ha := by
    unfold coordinateRatio HomogeneousLocalization.Away.mk
    congr 1
    <;> simp
  rw [hr, dehom_fraction, binary_dehom_other K i j h]

def chartPolynomialMap (i j : Fin 2) : K[X] →+* AwayChart K i :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom (grade K)
      (Submonoid.powers (MvPolynomial.X i))).comp (constantHom K))
    (coordinateRatio K i j)

theorem dehom_constant (i : Fin 2) (a : K) :
    dehomMap K i (HomogeneousLocalization.fromZeroRingHom (grade K)
      (Submonoid.powers (MvPolynomial.X i)) (constantHom K a)) = C a := by
  have ha : (MvPolynomial.C a : BinaryRing K) ∈ grade K (0 • (1 : ℕ)) := by
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 2) a)
  change dehomMap K i (HomogeneousLocalization.Away.mk (grade K)
      (coordinate_homogeneous K i) 0 (MvPolynomial.C a) ha) = C a
  rw [dehom_fraction]
  simp [binaryDehom]

theorem dehom_polynomial_leftInverse (i j : Fin 2) (h : j ≠ i) :
    Function.LeftInverse (dehomMap K i) (chartPolynomialMap K i j) := by
  have he : (dehomMap K i).comp (chartPolynomialMap K i j) = RingHom.id K[X] := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change dehomMap K i (chartPolynomialMap K i j (C a)) = C a
      change dehomMap K i (Polynomial.eval₂
        ((HomogeneousLocalization.fromZeroRingHom (grade K)
          (Submonoid.powers (MvPolynomial.X i))).comp (constantHom K))
        (coordinateRatio K i j) (C a)) = C a
      simp only [Polynomial.eval₂_C, RingHom.comp_apply]
      exact dehom_constant K i a
    · change dehomMap K i (chartPolynomialMap K i j X) = X
      change dehomMap K i (Polynomial.eval₂
        ((HomogeneousLocalization.fromZeroRingHom (grade K)
          (Submonoid.powers (MvPolynomial.X i))).comp (constantHom K))
        (coordinateRatio K i j) X) = X
      simp only [Polynomial.eval₂_X]
      exact dehom_ratio K i j h
  intro p
  exact congrArg (fun f : K[X] →+* K[X] => f p) he

theorem chart_polynomial_injective (i j : Fin 2) (h : j ≠ i) :
    Function.Injective (chartPolynomialMap K i j) :=
  (dehom_polynomial_leftInverse K i j h).injective

theorem dehom_surjective (i j : Fin 2) (h : j ≠ i) :
    Function.Surjective (dehomMap K i) :=
  (dehom_polynomial_leftInverse K i j h).surjective

end
end PaperIII.LevelFiveProjDehomogenization
