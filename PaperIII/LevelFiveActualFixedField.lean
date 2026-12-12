import PaperIII.LevelFiveEulerFunctionField

/-! Instantiate the invariant function field on the actual exponent-one
Euler extension. This does not yet construct the smooth proper genus-two
quotient, its RM endomorphism, or the motivic trace identification. -/
namespace PaperIII.LevelFiveActualFixedField
open Polynomial LevelFiveEulerFunctionField LevelFiveInvariantField
noncomputable section
variable {K : Type*} [Field K] [CharZero K] (t : K)

set_option maxHeartbeats 2000000 in
theorem normalized_square_ne_one : (normalizedY t)^2 ≠ 1 := by
  intro hy
  have h10 : normalizedY t ^ 10 = 1 := by
    rw [show (10 : ℕ) = 2*5 by decide, pow_mul, hy, one_pow]
  have he := (eq_div_iff (one_sub_x_ne_zero t)).mp (normalized_equation t)
  change normalizedY t^5 * (1-xCoord t) =
    xCoord t * (1-algebraMap K (EulerField t) t*xCoord t) at he
  have hs := congrArg (fun z : EulerField t => z^2) he
  rw [mul_pow, ← pow_mul, show (5*2 : ℕ) = 10 by decide, h10, one_mul] at hs
  let p : K[X] := (X*(1-C t*X))^2-(1-X)^2
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun q : K[X] => q.eval 0) h
    simpa [p] using hh
  apply hp
  apply baseHom_injective t
  rw [map_zero]
  simp only [p,map_sub,map_pow,map_mul,map_one,baseHom_C]
  change (xCoord t * (1-algebraMap K (EulerField t) t*xCoord t))^2 -
    (1-xCoord t)^2 = 0
  exact sub_eq_zero.mpr hs.symm

theorem normalized_sub_one_ne_zero : normalizedY t - 1 ≠ 0 := by
  intro h
  exact normalized_square_ne_one t (by rw [sub_eq_zero.mp h,one_pow])

theorem inversion_moves_normalized (ht : t ≠ 0) :
    inversion t ht (normalizedY t) ≠ normalizedY t := by
  intro h
  change inversionHom t ht (normalizedY t) = normalizedY t at h
  rw [inversion_y] at h
  have hh := congrArg (fun z : EulerField t => z * normalizedY t) h
  rw [inv_mul_cancel₀ (normalized_ne_zero t)] at hh
  exact normalized_square_ne_one t (by simpa only [pow_two] using hh.symm)

def actualQuotientField : IntermediateField K (EulerField t) :=
  quotientField K t (xCoord t) (normalizedY t)

theorem actual_quotient_eq_fixed (ht : t ≠ 0) :
    actualQuotientField t = FixedBy.intermediateField K (EulerField t) (inversion t ht) := by
  have ha : algebraMap K (EulerField t) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  apply quotient_eq_fixed K t (xCoord t) (normalizedY t) (inversion t ht)
  · exact inversion_x t ht
  · exact inversion_y t ht
  · exact inversion_moves_normalized t ht
  · exact ha
  · have htwo : (2 : EulerField t) ≠ 0 := by
      have h := (_root_.map_ne_zero (algebraMap K (EulerField t))).mpr (show (2 : K) ≠ 0 by norm_num)
      simpa only [map_ofNat] using h
    exact mul_ne_zero htwo ha
  · exact x_ne_zero t
  · exact normalized_ne_zero t
  · exact normalized_sub_one_ne_zero t
  · exact one_sub_x_ne_zero t
  · exact normalized_equation t
  · exact normalized_generates t

theorem actual_quotient_sextic :
    LevelFiveQuotientCoordinates.vCoord (algebraMap K (EulerField t) t)
      (xCoord t) (normalizedY t) ^ 2 =
      (LevelFiveQuotientCoordinates.uCoord (normalizedY t)-2) *
        (LevelFiveQuotientCoordinates.uCoord (normalizedY t)^5 -
         5*LevelFiveQuotientCoordinates.uCoord (normalizedY t)^3 +
         5*LevelFiveQuotientCoordinates.uCoord (normalizedY t)+2-
         4*algebraMap K (EulerField t) t) :=
  LevelFiveQuotientCoordinates.quotient_sextic _ _ _
    (normalized_ne_zero t) (one_sub_x_ne_zero t) (normalized_equation t)

end
end PaperIII.LevelFiveActualFixedField
