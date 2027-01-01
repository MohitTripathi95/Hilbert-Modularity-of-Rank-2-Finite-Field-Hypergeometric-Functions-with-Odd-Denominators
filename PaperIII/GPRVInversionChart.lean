import PaperIII.ActualAdmissibleNormalization
import PaperIII.TrackBNormalization
/-! Open Euler chart for the actual symmetric GPRV datum. Dividing the
original y-coordinate by 1-x puts the curve in the form
Y^N = (x(1-t*x)/(1-x))^m. The inversion of Proposition 9.5 is
implemented on this chart; extending it to the proper smooth curve
and identifying its cohomological projector remain separate tasks. -/
namespace PaperIII.GPRVInversionChart
noncomputable section
variable {F : Type*} [Field F]

def eulerRatio (t x : F) : F := x*(1-t*x)/(1-x)

theorem ratio_inversion (t x : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h1 : 1-x ≠ 0) (h2 : 1-t*x ≠ 0) :
    eulerRatio t (t*x)⁻¹ = (eulerRatio t x)⁻¹ := by
  have ht1 : 1-t*x ≠ 0 := h2
  have hi : 1-(t*x)⁻¹ ≠ 0 := by
    intro h
    have he : (t*x)⁻¹ = 1 := by linear_combination -h
    have he' := congrArg Inv.inv he
    simp at he'
    exact h2 (sub_eq_zero.mpr he'.symm)
  have htx : t*x ≠ 0 := mul_ne_zero ht hx
  have htx1 : t*x-1 ≠ 0 := by
    intro h
    exact h2 (by linear_combination -h)
  have hnum : x*(1-t*x) ≠ 0 := mul_ne_zero hx h2
  unfold eulerRatio
  field_simp [ht,hx,h1,h2,hi,htx,htx1,hnum]
  <;> ring

theorem normalized_euler_equation (N m : ℕ) (hm : m ≤ N)
    (t x y : F) (h1 : 1-x ≠ 0) :
    y^N = x^m*(1-x)^(N-m)*(1-t*x)^m ↔
      (y/(1-x))^N = (eulerRatio t x)^m := by
  unfold eulerRatio
  rw [div_pow,div_pow,mul_pow]
  rw [div_eq_div_iff (pow_ne_zero _ h1) (pow_ne_zero _ h1)]
  have he : (1-x)^N = (1-x)^(N-m)*(1-x)^m := by
    rw [← pow_add,Nat.sub_add_cancel hm]
  rw [he]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero m h1)
    calc y^N*(1-x)^m = (x^m*(1-t*x)^m)*((1-x)^(N-m)*(1-x)^m) := h
         _ = (x^m*(1-x)^(N-m)*(1-t*x)^m)*(1-x)^m := by ring

theorem inversion_preserves_euler (N m : ℕ) (t x Y : F)
    (ht : t ≠ 0) (hx : x ≠ 0) (h1 : 1-x ≠ 0) (h2 : 1-t*x ≠ 0)
    (hY : Y^N = (eulerRatio t x)^m) :
    (Y⁻¹)^N = (eulerRatio t (t*x)⁻¹)^m := by
  rw [ratio_inversion t x ht hx h1 h2,inv_pow,inv_pow,hY]

theorem inversion_twice (t x Y : F) (ht : t ≠ 0) (hx : x ≠ 0) :
    ((t*(t*x)⁻¹)⁻¹,Y⁻¹⁻¹) = (x,Y) := by
  apply Prod.ext
  · field_simp
  · exact inv_inv Y

theorem inversion_deck_relation (z Y : F) :
    (z*Y)⁻¹ = z⁻¹*Y⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hy : Y = 0
  · simp [hy]
  field_simp [hz,hy]


/-- The actual polynomial of the normalized Euler cover on the
branch-free affine chart. -/
def normalizedFiberPolynomial (N m : ℕ) (t x : F) : Polynomial F :=
  Polynomial.X^N - Polynomial.C ((eulerRatio t x)^m)

theorem normalized_fiber_root_iff (N m : ℕ) (t x Y : F) :
    (normalizedFiberPolynomial N m t x).eval Y = 0 ↔
      Y^N = (eulerRatio t x)^m := by
  simp [normalizedFiberPolynomial,sub_eq_zero]

/-- At all points of the branch-free chart the Kummer polynomial has
nonvanishing derivative in the fiber coordinate when char F ∤ N.
This is the explicit local Jacobian calculation, not a global
smooth-proper model or an etale-cohomology construction. -/
theorem normalized_fiber_derivative_ne_zero
    (N m : ℕ) (t x Y : F) (hN : (N:F) ≠ 0)
    (hx : x ≠ 0) (h1 : 1-x ≠ 0) (h2 : 1-t*x ≠ 0)
    (hY : Y^N = (eulerRatio t x)^m) :
    ((normalizedFiberPolynomial N m t x).derivative).eval Y ≠ 0 := by
  have hr : eulerRatio t x ≠ 0 := div_ne_zero (mul_ne_zero hx h2) h1
  have hn : N ≠ 0 := by intro h; subst N; simp at hN
  have hy : Y ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hY
    exact (pow_ne_zero m hr) hY.symm
  simp only [normalizedFiberPolynomial,Polynomial.derivative_sub,
    Polynomial.derivative_X_pow,Polynomial.derivative_C,sub_zero,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact mul_ne_zero hN (pow_ne_zero _ hy)

theorem normalized_fiber_inversion_root
    (N m : ℕ) (t x Y : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h1 : 1-x ≠ 0) (h2 : 1-t*x ≠ 0)
    (hY : (normalizedFiberPolynomial N m t x).eval Y = 0) :
    (normalizedFiberPolynomial N m t (t*x)⁻¹).eval Y⁻¹ = 0 := by
  apply (normalized_fiber_root_iff N m t _ _).mpr
  exact inversion_preserves_euler N m t x Y ht hx h1 h2
    ((normalized_fiber_root_iff N m t x Y).mp hY)

end
end PaperIII.GPRVInversionChart
