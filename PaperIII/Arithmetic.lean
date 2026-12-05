import Mathlib

/-! Elementary components of the manuscript's arithmetic arguments.
These are not full manuscript certifications. -/
namespace PaperIII

set_option autoImplicit false

/-- Arithmetic component of Lemma `lem:generalblock`. -/
theorem block_parameter_difference (L d m b c : ℚ)
    (hL : L ≠ 0) (hd : d ≠ 0) (h : m - L * b = c * d) :
    m / (L * d) - b / d = c / L := by
  field_simp
  linear_combination h

/-- The field-theoretic obstruction used in `lem:genericresidual`. -/
theorem trace_obstruction {F : Type*} [Field F] (u : F)
    (hu : u ≠ 0) (h : u + u⁻¹ = 2) : u = 1 := by
  have hmul := congrArg (fun x : F => x * u) h
  have hs : (u - 1) ^ 2 = 0 := by
    rw [add_mul, inv_mul_cancel₀ hu] at hmul
    linear_combination hmul
  exact sub_eq_zero.mp (pow_eq_zero hs)

/-- Entrywise trace-square identity; independent of automorphy. -/
theorem frobenius_square_trace {R : Type*} [CommRing R]
    (a b c d : R) :
    (a*a+b*c)+(c*b+d*d) = (a+d)^2-2*(a*d-b*c) := by
  ring

/-- Rational simplification of the level-three discriminant expression. -/
theorem level_three_discriminant (t : ℚ) :
    (t / 27)^3 * (1 - t) = t^3 * (1 - t) / 3^9 := by
  ring

end PaperIII
