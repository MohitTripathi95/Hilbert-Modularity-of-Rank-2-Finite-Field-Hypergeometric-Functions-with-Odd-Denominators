import PaperIII.GPRVInversionChart
import PaperIII.TameBranchParameter
import PaperIII.ActualLevelFiveResidue

/-! Explicit invariant coordinates for the level-five GPRV involution.
On the exponent-one normalized chart, Y^5=x(1-t*x)/(1-x).
Put W=2*t*x-(1+Y^5), U=Y+Y^(-1), V=W*(Y-1)/Y^3.
The inversion (x,Y) -> (1/(t*x),1/Y) fixes U,V and gives the
sextic quotient equation. This is an algebraic step toward the
proper quotient curve and real multiplication in GPRV Theorem 9.2,
not a claim that those geometric and motivic steps are proved. -/
namespace PaperIII.LevelFiveQuotientCoordinates
noncomputable section
variable {F : Type*} [Field F]

def wCoord (t x y : F) : F := 2*t*x-(1+y^5)
def uCoord (y : F) : F := y+y⁻¹
def vCoord (t x y : F) : F := wCoord t x y*(y-1)/y^3

theorem fifthPower_quadratic (t x y : F) (h1 : 1-x ≠ 0)
    (hy : y^5 = GPRVInversionChart.eulerRatio t x) :
    t*x^2-(1+y^5)*x+y^5 = 0 := by
  have h := (eq_div_iff h1).mp hy
  change y^5*(1-x) = x*(1-t*x) at h
  linear_combination h

theorem wCoord_square (t x y : F) (h1 : 1-x ≠ 0)
    (hy : y^5 = GPRVInversionChart.eulerRatio t x) :
    wCoord t x y ^ 2 = y^10+(2-4*t)*y^5+1 := by
  unfold wCoord
  linear_combination 4*t*fifthPower_quadratic t x y h1 hy

theorem uCoord_inversion (y : F) : uCoord y⁻¹ = uCoord y := by
  simp only [uCoord,inv_inv,add_comm]

theorem wCoord_inversion (t x y : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (hy0 : y ≠ 0) (h1 : 1-x ≠ 0)
    (hy : y^5 = GPRVInversionChart.eulerRatio t x) :
    wCoord t (t*x)⁻¹ y⁻¹ = -wCoord t x y / y^5 := by
  have h := fifthPower_quadratic t x y h1 hy
  unfold wCoord
  field_simp [ht,hx,hy0]
  <;> linear_combination -2*h

theorem vCoord_inversion (t x y : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (hy0 : y ≠ 0) (h1 : 1-x ≠ 0)
    (hy : y^5 = GPRVInversionChart.eulerRatio t x) :
    vCoord t (t*x)⁻¹ y⁻¹ = vCoord t x y := by
  unfold vCoord
  rw [wCoord_inversion t x y ht hx hy0 h1 hy]
  field_simp [hy0]
  <;> ring

theorem chebyshev_five (y : F) (hy : y ≠ 0) :
    uCoord y ^ 5 - 5*uCoord y ^ 3 + 5*uCoord y = y^5+(y⁻¹)^5 := by
  unfold uCoord
  field_simp [hy]
  <;> ring

theorem quotient_sextic (t x y : F) (hy0 : y ≠ 0) (h1 : 1-x ≠ 0)
    (hy : y^5 = GPRVInversionChart.eulerRatio t x) :
    vCoord t x y ^ 2 =
      (uCoord y-2)*(uCoord y^5-5*uCoord y^3+5*uCoord y+2-4*t) := by
  rw [show uCoord y^5-5*uCoord y^3+5*uCoord y =
      y^5+(y⁻¹)^5 from chebyshev_five y hy0]
  unfold vCoord
  rw [div_pow,mul_pow,wCoord_square t x y h1 hy]
  unfold uCoord
  field_simp [hy0]
  <;> ring

theorem recover_y_quadratic (y : F) (hy : y ≠ 0) :
    y^2-uCoord y*y+1 = 0 := by
  unfold uCoord
  field_simp [hy]
  <;> ring

theorem recover_w (t x y : F) (hy : y-1 ≠ 0) (hy0 : y ≠ 0) :
    vCoord t x y*y^3/(y-1) = wCoord t x y := by
  unfold vCoord
  field_simp [hy,hy0]

end
end PaperIII.LevelFiveQuotientCoordinates
