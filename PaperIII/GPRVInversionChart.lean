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

end
end PaperIII.GPRVInversionChart
