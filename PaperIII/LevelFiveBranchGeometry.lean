import PaperIII.LevelFiveChartOverlap
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Both actual chart equations have no simultaneous vanishing of
their partial derivatives on geometric points. The six finite
branch coordinates are counted in the algebraic closure. This is
not yet the scheme smoothness or genus theorem. -/
namespace PaperIII.LevelFiveBranchGeometry
open Polynomial LevelFiveSexticGeometry LevelFiveChartOverlap
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2000000

theorem infinity_eval (t s : K) :
    (infinitySextic t).eval s = infinityPolynomial t s := by
  simp only [infinitySextic,infinityPolynomial,eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_C,eval_one]

theorem infinity_derivative_eval (t s : K) :
    (infinitySextic t).derivative.eval s =
      -2*(1-5*s^2+5*s^4+(2-4*t)*s^5) +
      (1-2*s)*(-10*s+20*s^3+5*(2-4*t)*s^4) := by
  simp [infinitySextic,Polynomial.derivative_mul,Polynomial.derivative_X_pow] <;> ring_nf <;> simp

theorem inverse_derivative_identity (t s : K) (hs : s ≠ 0) :
    (infinitySextic t).derivative.eval s =
      6*s^5*(sextic t).eval s⁻¹ - s^4*(sextic t).derivative.eval s⁻¹ := by
  rw [infinity_derivative_eval,sextic_eval,sextic_derivative_eval]
  field_simp [hs] <;> ring

theorem infinity_no_multiple_root (t s : K) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (h : (infinitySextic t).eval s = 0) :
    (infinitySextic t).derivative.eval s ≠ 0 := by
  have hs : s ≠ 0 := by
    intro hz
    subst s
    rw [infinity_eval,infinity_value] at h
    exact one_ne_zero h
  have hf : (sextic t).eval s⁻¹ = 0 :=
    (mul_eq_zero.mp (show s^6*(sextic t).eval s⁻¹ = 0 by
      simpa only [inv_inv,← infinity_eval,h] using chart_overlap_equation t s⁻¹ (inv_ne_zero hs))).resolve_left
        (pow_ne_zero _ hs)
  rw [inverse_derivative_identity t s hs,hf,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hs) (no_multiple_root t s⁻¹ ht ht1 hf))

theorem affine_jacobian_nonvanishing (t x y : K) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (h : y^2 = (sextic t).eval x) :
    2*y ≠ 0 ∨ (sextic t).derivative.eval x ≠ 0 := by
  by_cases hy : y = 0
  · right
    rw [hy,zero_pow (by decide : 2 ≠ 0)] at h
    exact no_multiple_root t x ht ht1 h.symm
  · left
    exact mul_ne_zero (by norm_num) hy

theorem infinity_jacobian_nonvanishing (t s w : K) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (h : w^2 = (infinitySextic t).eval s) :
    2*w ≠ 0 ∨ (infinitySextic t).derivative.eval s ≠ 0 := by
  by_cases hw : w = 0
  · right
    rw [hw,zero_pow (by decide : 2 ≠ 0)] at h
    exact infinity_no_multiple_root t s ht ht1 h.symm
  · left
    exact mul_ne_zero (by norm_num) hw

theorem six_geometric_branch_coordinates (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Fintype.card ((sextic t).rootSet (AlgebraicClosure K)) = 6 := by
  rw [Polynomial.card_rootSet_eq_natDegree (sextic_separable t ht ht1) (IsAlgClosed.splits _)]
  exact sextic_degree t

theorem infinity_points (t w : K) :
    w^2 = (infinitySextic t).eval 0 ↔ w = 1 ∨ w = -1 := by
  rw [infinity_eval,infinity_value]
  constructor
  · intro h
    have h' : (w-1)*(w+1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · right
      linear_combination h'
  · rintro (rfl|rfl) <;> norm_num

end
end PaperIII.LevelFiveBranchGeometry
