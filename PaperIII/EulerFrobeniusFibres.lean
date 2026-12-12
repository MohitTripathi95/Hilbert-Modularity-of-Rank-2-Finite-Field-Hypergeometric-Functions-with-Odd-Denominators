import PaperIII.ActualEulerGeneralDeck
import Mathlib.FieldTheory.Finite.Basic

/-! Actual arithmetic Frobenius on every nonzero fibre of the normalized
Euler cover over a finite field. No point-count/cohomology comparison
is assumed proved here. The residue power character is identified
before any comparison with coefficient-field multiplicative characters. -/
namespace PaperIII.EulerFrobeniusFibres
open GPRVInversionChart
noncomputable section
variable {F A : Type*} [Field F] [Fintype F] [Field A] [Algebra F A]

def residueDeck (d : ℕ) (a : F) : F := a^d

theorem residueDeck_power (N d : ℕ) (a : F) (ha : a ≠ 0)
    (hq : Fintype.card F - 1 = N*d) : residueDeck d a ^ N = 1 := by
  unfold residueDeck
  rw [← pow_mul, Nat.mul_comm d N, ← hq]
  exact FiniteField.pow_card_sub_one_eq_one a ha

theorem fibre_arithmetic_frobenius (N d : ℕ) (a : F) (y : A)
    (hq : Fintype.card F - 1 = N*d)
    (hy : y^N = algebraMap F A a) :
    y ^ Fintype.card F = algebraMap F A (residueDeck d a) * y := by
  have hcard : Fintype.card F = N*d+1 := by
    have hp : 0 < Fintype.card F := Fintype.card_pos
    omega
  rw [hcard, pow_succ, pow_mul, hy]
  rw [residueDeck, map_pow]

theorem twisted_fixed_iff (N d : ℕ) (a z : F) (y : A)
    (hq : Fintype.card F - 1 = N*d)
    (hy : y^N = algebraMap F A a) (hy0 : y ≠ 0) :
    y ^ Fintype.card F = algebraMap F A z*y ↔ z = residueDeck d a := by
  rw [fibre_arithmetic_frobenius N d a y hq hy]
  constructor
  · intro he
    exact ((algebraMap F A).injective (mul_right_cancel₀ hy0 he)).symm
  · rintro rfl
    rfl

theorem normalized_euler_frobenius (N m d : ℕ) (t x : F) (y : A)
    (hq : Fintype.card F - 1 = N*d)
    (hy : y^N = algebraMap F A ((eulerRatio t x)^m)) :
    y ^ Fintype.card F =
      algebraMap F A ((residueDeck d (eulerRatio t x))^m)*y := by
  rw [fibre_arithmetic_frobenius N d _ y hq hy]
  congr 1
  unfold residueDeck
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m d]

end
end PaperIII.EulerFrobeniusFibres
