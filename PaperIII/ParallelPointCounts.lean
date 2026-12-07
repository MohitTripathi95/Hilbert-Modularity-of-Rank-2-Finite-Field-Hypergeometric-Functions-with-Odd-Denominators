import Mathlib

/-! Track E: normalized projective charts for proposition 81, and
the discriminant calculation for proposition 80. All numerical
certificates use kernel reduction, not native_decide. -/
namespace PaperIII.ParallelPointCounts
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def affinePoints181 : Finset (ZMod 181 × ZMod 181) :=
  Finset.univ.filter fun p => p.2^2+3*p.1*p.2+2*p.2=p.1^3

/-- The projective points at infinity, with the unique nonzero
Y coordinate normalized to 1. X^3=0 forces X=0. -/
def infinityPoints181 : Finset (ZMod 181) :=
  Finset.univ.filter fun x => x^3=0

theorem infinity_points181 : infinityPoints181.card = 1 := by decide

/-- A count by vertical fibers, using the actual finite field. -/
def verticalCount181 (x : ZMod 181) : ℕ :=
  (Finset.univ.filter fun y : ZMod 181 => y^2+3*x*y+2*y=x^3).card

theorem count_affine181 : (∑ x : ZMod 181, verticalCount181 x) = 197 := by decide

theorem count181 : (∑ x : ZMod 181, verticalCount181 x) +
    infinityPoints181.card = 198 := by rw [count_affine181,infinity_points181]

theorem trace181 : (181:ℤ)+1-
    ((∑ x : ZMod 181, verticalCount181 x) + infinityPoints181.card : ℕ) = -16 := by
  rw [count181]
  norm_num

theorem level_three_actual_discriminant (t : ℚ) :
    -8*(t/27)^3-27*((t/27)^2)^2+9*(t/27)*(t/27)^2 =
      t^3*(1-t)/3^9 := by ring

/-- On the specified tangent y=0, the cubic intersection polynomial
is exactly X^3. The elliptic group-law torsion bridge is separate. -/
theorem tangent_triple_intersection (t x : ℚ) :
    (0:ℚ)^2+x*0+(t/27)*0-x^3 = -x^3 := by ring

end PaperIII.ParallelPointCounts
