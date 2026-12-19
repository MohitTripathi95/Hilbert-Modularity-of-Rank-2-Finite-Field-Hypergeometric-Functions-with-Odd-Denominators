import PaperIII.ActualEulerGeneralDeck
import Mathlib.FieldTheory.Finite.Basic

/-! Actual arithmetic Frobenius on the unshifted Euler affine
coordinate ring after extending scalars to an algebraic closure.
The proper model and the geometric Lefschetz comparison are separate. -/
namespace PaperIII.EulerArithmeticFrobeniusRoot
open Polynomial ActualEulerGeneralDeck Manuscript16Parameters AlgebraicGeometry CategoryTheory
noncomputable section
variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω]
variable (N m : ℕ) (t : F)

theorem radicand_fixed (σ : Ω ≃ₐ[F] Ω) :
    (radicand N m (algebraMap F Ω t)).map σ.toRingHom =
      radicand N m (algebraMap F Ω t) := by
  simp [radicand, σ.commutes]

theorem equation_fixed (σ : Ω ≃ₐ[F] Ω) :
    (eulerPolynomial N m (algebraMap F Ω t)).map (Polynomial.mapRingHom σ.toRingHom) =
      eulerPolynomial N m (algebraMap F Ω t) := by
  change (Polynomial.X^N - Polynomial.C (radicand N m (algebraMap F Ω t))).map
    (Polynomial.mapRingHom σ.toRingHom) = _
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have h : (Polynomial.mapRingHom σ.toRingHom) (radicand N m (algebraMap F Ω t)) =
      radicand N m (algebraMap F Ω t) := radicand_fixed F Ω N m t σ
  rw [h] <;> rfl

def rootCoefficientMap (σ : Ω ≃ₐ[F] Ω) :
    RootRing N m (algebraMap F Ω t) →+* RootRing N m (algebraMap F Ω t) :=
  AdjoinRoot.map (Polynomial.mapRingHom σ.toRingHom)
    (eulerPolynomial N m (algebraMap F Ω t))
    (eulerPolynomial N m (algebraMap F Ω t))
    (by rw [equation_fixed])

theorem rootCoefficient_of (σ : Ω ≃ₐ[F] Ω) (a : Polynomial Ω) :
    rootCoefficientMap F Ω N m t σ
      (AdjoinRoot.of (eulerPolynomial N m (algebraMap F Ω t)) a) =
    AdjoinRoot.of (eulerPolynomial N m (algebraMap F Ω t)) (a.map σ.toRingHom) := by
  unfold rootCoefficientMap
  rw [AdjoinRoot.map_of] <;> rfl

theorem rootCoefficient_root (σ : Ω ≃ₐ[F] Ω) :
    rootCoefficientMap F Ω N m t σ
      (AdjoinRoot.root (eulerPolynomial N m (algebraMap F Ω t))) =
    AdjoinRoot.root (eulerPolynomial N m (algebraMap F Ω t)) := by
  simp [rootCoefficientMap]

theorem rootCoefficient_deck (σ : Ω ≃ₐ[F] Ω) (z : rootsOfUnity N Ω)
    (hz : σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)) :
    (rootCoefficientMap F Ω N m t σ).comp (rootDeck N m (algebraMap F Ω t) z) =
    (rootDeck N m (algebraMap F Ω t) z).comp (rootCoefficientMap F Ω N m t σ) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of, rootCoefficient_of]
  · have hfix : σ.toRingHom ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω) := hz
    simp only [RingHom.comp_apply, rootDeck_root, rootCoefficient_root, map_mul, scale,
      rootCoefficient_of, Polynomial.map_C, hfix]

variable [Fintype F]

def arithmeticRootFrobenius :
    RootRing N m (algebraMap F (AlgebraicClosure F) t) →+*
      RootRing N m (algebraMap F (AlgebraicClosure F) t) :=
  rootCoefficientMap F (AlgebraicClosure F) N m t
    (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F))

theorem arithmeticRootFrobenius_root :
    arithmeticRootFrobenius F N m t
      (AdjoinRoot.root (eulerPolynomial N m (algebraMap F (AlgebraicClosure F) t))) =
    AdjoinRoot.root (eulerPolynomial N m (algebraMap F (AlgebraicClosure F) t)) :=
  rootCoefficient_root _ _ _ _ _ _

end
end PaperIII.EulerArithmeticFrobeniusRoot
