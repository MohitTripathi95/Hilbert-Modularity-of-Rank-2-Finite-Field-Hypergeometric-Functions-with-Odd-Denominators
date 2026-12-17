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
    (MvPolynomial.uniqueAlgEquiv K (PUnit : Type)).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv (σ := (PUnit : Type)) K L).trans
      (MvPolynomial.uniqueAlgEquiv L (PUnit : Type)))

private theorem polynomialTensor_X :
    polynomialTensor K L (1 ⊗ₜ[K] (X : K[X])) = (X : L[X]) := by
  have hk : (MvPolynomial.uniqueAlgEquiv K (PUnit : Type)).symm (X : K[X]) =
      MvPolynomial.X (R := K) PUnit.unit := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X PUnit.unit) X = _
    rw [Polynomial.eval₂_X]
  have hl : (MvPolynomial.uniqueAlgEquiv L (PUnit : Type))
      (MvPolynomial.X (R := L) PUnit.unit) = X := by
    change MvPolynomial.eval₂ Polynomial.C (fun _ => (X : L[X])) (MvPolynomial.X PUnit.unit) = _
    rw [MvPolynomial.eval₂_X]
  have ht : MvPolynomial.algebraTensorAlgEquiv (σ := (PUnit : Type)) K L
      (1 ⊗ₜ[K] MvPolynomial.X (R := K) PUnit.unit) =
        MvPolynomial.X (R := L) PUnit.unit := by
    apply (MvPolynomial.algebraTensorAlgEquiv (σ := (PUnit : Type)) K L).symm.injective
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.algebraTensorAlgEquiv_symm_X]
  unfold polynomialTensor
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.trans_apply]
  change (MvPolynomial.uniqueAlgEquiv L (PUnit : Type))
    (MvPolynomial.algebraTensorAlgEquiv (σ := (PUnit : Type)) K L
      (1 ⊗ₜ[K] (MvPolynomial.uniqueAlgEquiv K (PUnit : Type)).symm X)) = X
  rw [hk, ht, hl]

theorem polynomialTensor_one (p : K[X]) :
    polynomialTensor K L (1 ⊗ₜ[K] p) = p.map (algebraMap K L) := by
  let inc : K[X] →ₐ[K] L ⊗[K] K[X] := Algebra.TensorProduct.includeRight
  let f : K[X] →+* L[X] := (polynomialTensor K L).toRingHom.comp inc.toRingHom
  let g : K[X] →+* L[X] := Polynomial.mapRingHom (algebraMap K L)
  have hc (a : K) : f (C a) = g (C a) := by
    have he := congrArg
      (fun h : K →+* L ⊗[K] K[X] => h a)
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := K) (A := L) (B := K[X]))
    change algebraMap L (L ⊗[K] K[X]) (algebraMap K L a) =
      (1 ⊗ₜ[K] (C a : K[X])) at he
    change polynomialTensor K L (1 ⊗ₜ[K] (C a : K[X])) =
      Polynomial.map (algebraMap K L) (C a)
    rw [← he, Polynomial.map_C]
    exact (polynomialTensor K L).commutes (algebraMap K L a)
  have hx : f X = g X := by
    change polynomialTensor K L (1 ⊗ₜ[K] (X : K[X])) =
      Polynomial.map (algebraMap K L) X
    rw [Polynomial.map_X]
    exact polynomialTensor_X K L
  have h : f = g := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      exact hc
    · exact hx
  exact congrArg (fun e : K[X] →+* L[X] => e p) h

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
      (eqn (p.map (algebraMap K L))) (by
        change Associated ((tensorEquation K L p).map (polynomialTensor K L).toRingHom)
          (eqn (p.map (algebraMap K L)))
        rw [tensor_equation_map]))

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
