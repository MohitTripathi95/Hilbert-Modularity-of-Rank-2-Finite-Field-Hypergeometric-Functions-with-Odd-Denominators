import PaperIII.TameUnitChart
import PaperIII.Manuscript16Parameters

/-! Explicit unit factors in the four local coordinates of the
Euler equation. At the three finite sections use x, 1-x, 1-t*x.
At infinity use z=1/x and the coordinate y*z^2. These identities
supply the actual local polynomials used in tame unit extraction. -/
namespace PaperIII.EulerFourBranchUnits
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def unitZero (N m : ℕ) (t : K) : K[X] :=
  (1-X)^(N-m)*(1-C t*X)^m

def unitOne (m : ℕ) (t : K) : K[X] :=
  (1-X)^m*(1-C t*(1-X))^m

def unitInverse (N m : ℕ) (t : K) : K[X] :=
  (C t⁻¹*(1-X))^m*(1-C t⁻¹*(1-X))^(N-m)

def unitInfinity (N m : ℕ) (t : K) : K[X] :=
  (X-1)^(N-m)*(X-C t)^m

theorem unitZero_at_zero (N m : ℕ) (t : K) :
    (unitZero N m t).eval 0 = 1 := by simp [unitZero]

theorem unitOne_at_zero (m : ℕ) (t : K) (h : t ≠ 1) :
    (unitOne m t).eval 0 ≠ 0 := by
  simp [unitOne, sub_ne_zero.mpr (Ne.symm h)]

theorem unitInverse_at_zero (N m : ℕ) (t : K) (ht : t ≠ 0) (h : t ≠ 1) :
    (unitInverse N m t).eval 0 ≠ 0 := by
  have hi : t⁻¹ ≠ 1 := by
    intro he
    apply h
    simpa using congrArg Inv.inv he
  simp [unitInverse, ht, sub_ne_zero.mpr (Ne.symm hi)]

theorem unitInfinity_at_zero (N m : ℕ) (t : K) (ht : t ≠ 0) :
    (unitInfinity N m t).eval 0 ≠ 0 := by
  simp [unitInfinity, ht]

theorem zero_factor (N m : ℕ) (t : K) :
    Manuscript16Parameters.radicand N m t = X^m * unitZero N m t := by
  simp [Manuscript16Parameters.radicand,unitZero,mul_assoc]

theorem one_factor (N m : ℕ) (t x : K) :
    (Manuscript16Parameters.radicand N m t).eval (1-x) =
      x^(N-m) * (unitOne m t).eval x := by
  simp only [Manuscript16Parameters.radicand,unitOne,eval_mul,eval_pow,
    eval_X,eval_sub,eval_one,eval_C,sub_sub_cancel]
  ring

theorem inverse_factor (N m : ℕ) (t x : K) (ht : t ≠ 0) :
    (Manuscript16Parameters.radicand N m t).eval (t⁻¹*(1-x)) =
      x^m * (unitInverse N m t).eval x := by
  have he : 1-t*(t⁻¹*(1-x)) = x := by
    rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul,sub_sub_cancel]
  simp only [Manuscript16Parameters.radicand,unitInverse,eval_mul,eval_pow,
    eval_X,eval_sub,eval_one,eval_C,he]
  ring

theorem infinity_factor (N m : ℕ) (t z : K) (hm : m ≤ N) (hz : z ≠ 0) :
    z^(2*N) * (Manuscript16Parameters.radicand N m t).eval z⁻¹ =
      z^(N-m) * (unitInfinity N m t).eval z := by
  have h1 : 1-z⁻¹ = (z-1)/z := by field_simp
  have h2 : 1-t*z⁻¹ = (z-t)/z := by field_simp
  have he : N-m + m = N := Nat.sub_add_cancel hm
  have hex : 2*N = (N-m) + m + (N-m) + m := by omega
  simp only [Manuscript16Parameters.radicand,unitInfinity,eval_mul,eval_pow,
    eval_X,eval_sub,eval_one,eval_C,h1,h2,inv_pow,div_pow]
  rw [hex,pow_add,pow_add,pow_add]
  field_simp
  <;> ring

end
end PaperIII.EulerFourBranchUnits
