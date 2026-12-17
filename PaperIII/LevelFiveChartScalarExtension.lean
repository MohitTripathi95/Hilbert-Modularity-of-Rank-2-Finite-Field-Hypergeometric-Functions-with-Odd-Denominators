import PaperIII.LevelFiveCurveConnectedness
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Actual tensor scalar-extension equivalences for both affine chart rings.
Scheme base change and compatibility with the overlap are separate. -/
namespace PaperIII.LevelFiveChartScalarExtension
open Polynomial Algebra
open scoped TensorProduct
open LevelFiveSexticGeometry LevelFiveChartOverlap
noncomputable section
universe u v
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [CharZero K] [CharZero L]

def polynomialTensor : L ⊗[K] K[X] ≃ₐ[L] L[X] :=
  (Algebra.TensorProduct.congr (.refl : L ≃ₐ[L] L)
    (MvPolynomial.uniqueAlgEquiv K PUnit).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv (σ := PUnit) K L).trans
      (MvPolynomial.uniqueAlgEquiv L PUnit))

theorem polynomialTensor_one (p : K[X]) :
    polynomialTensor K L (1 ⊗ₜ[K] p) = p.map (algebraMap K L) := by
  have h : ((polynomialTensor K L).toAlgHom.restrictScalars K).comp
      (Algebra.TensorProduct.includeRight : K[X] →ₐ[K] L ⊗[K] K[X]) =
      (aeval (X : L[X]) : K[X] →ₐ[K] L[X]) := by
    apply Polynomial.algHom_ext
    simp [polynomialTensor, MvPolynomial.uniqueAlgEquiv]
  have hp := AlgHom.congr_fun h p
  change polynomialTensor K L (1 ⊗ₜ[K] p) = aeval (X : L[X]) p at hp
  rw [hp, aeval_def, eval₂_eq_eval_map, eval_X_left]

theorem equation_map (p : K[X]) :
    (eqn p).map (Polynomial.mapRingHom (algebraMap K L)) =
      eqn (p.map (algebraMap K L)) := by
  simp [eqn, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

def tensorEquation (p : K[X]) : (L ⊗[K] K[X])[X] :=
  (eqn p).map (Algebra.TensorProduct.includeRight : K[X] →ₐ[K] L ⊗[K] K[X]).toRingHom

theorem tensor_equation_map (p : K[X]) :
    (tensorEquation K L p).map (polynomialTensor K L).toRingHom =
      eqn (p.map (algebraMap K L)) := by
  unfold tensorEquation
  rw [Polynomial.map_map]
  have h : (polynomialTensor K L).toRingHom.comp
      (Algebra.TensorProduct.includeRight : K[X] →ₐ[K] L ⊗[K] K[X]).toRingHom =
      Polynomial.mapRingHom (algebraMap K L) := by
    apply RingHom.ext
    intro q
    exact polynomialTensor_one K L q
  rw [h, equation_map]

def chartTensorEquiv (p : K[X]) :
    L ⊗[K] ChartRing p ≃ₐ[L] ChartRing (p.map (algebraMap K L)) :=
  (AdjoinRoot.tensorAlgEquiv (eqn p) (tensorEquation K L p) rfl).trans
    (AdjoinRoot.mapAlgEquiv (polynomialTensor K L) (tensorEquation K L p)
      (eqn (p.map (algebraMap K L))) (by rw [tensor_equation_map]))

theorem sextic_map (t : K) :
    (sextic t).map (algebraMap K L) = sextic (algebraMap K L t) := by
  simp only [sextic,dicksonFive,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_sub,map_mul,map_ofNat,Polynomial.map_ofNat]

theorem infinity_sextic_map (t : K) :
    (infinitySextic t).map (algebraMap K L) = infinitySextic (algebraMap K L t) := by
  simp only [infinitySextic,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_sub,map_mul,map_ofNat,Polynomial.map_one,Polynomial.map_ofNat]

def affine_chart_scalar_extension (t : K) :
    L ⊗[K] ChartRing (sextic t) ≃ₐ[L] ChartRing (sextic (algebraMap K L t)) := by
  rw [← sextic_map K L t]
  exact chartTensorEquiv K L (sextic t)

def infinity_chart_scalar_extension (t : K) :
    L ⊗[K] ChartRing (infinitySextic t) ≃ₐ[L] ChartRing (infinitySextic (algebraMap K L t)) := by
  rw [← infinity_sextic_map K L t]
  exact chartTensorEquiv K L (infinitySextic t)

end
end PaperIII.LevelFiveChartScalarExtension
