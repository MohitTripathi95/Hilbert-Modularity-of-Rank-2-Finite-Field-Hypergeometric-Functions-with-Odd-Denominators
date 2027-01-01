import PaperIII.ActualEuler
import PaperIII.GPRVInversionChart
import PaperIII.ManuscriptFields
import PaperIII.LevelFiveDescent

/-! The actual normalized Euler finite sum is invariant under inversion
of its character. This yields trace-value containment for the explicit
Euler sums, without assuming the GPRV motivic descent theorem. -/
namespace PaperIII.EulerTraceRealField
open ManuscriptFields
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

def inversionPerm (t : F) (ht : t ≠ 0) : Equiv.Perm F where
  toFun x := (t*x)⁻¹
  invFun x := (t*x)⁻¹
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact congrArg Prod.fst (GPRVInversionChart.inversion_twice t x (1:F) ht hx)
  right_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact congrArg Prod.fst (GPRVInversionChart.inversion_twice t x (1:F) ht hx)

theorem inverse_integrand {K : Type*} [Field K] (A : MulChar F K)
    (t : F) (ht : t ≠ 0) (x : F) :
    A (GPRVInversionChart.eulerRatio t ((t*x)⁻¹)) =
      A⁻¹ (GPRVInversionChart.eulerRatio t x) := by
  by_cases hx : x = 0
  · subst x
    simp [GPRVInversionChart.eulerRatio, MulChar.map_zero]
  by_cases h1 : x = 1
  · subst x
    simp [GPRVInversionChart.eulerRatio, ht, MulChar.map_zero]
  by_cases h2 : t*x = 1
  · simp [GPRVInversionChart.eulerRatio, h2, MulChar.map_zero]
  rw [GPRVInversionChart.ratio_inversion t x ht hx (sub_ne_zero.mpr (Ne.symm h1))
    (sub_ne_zero.mpr (Ne.symm h2)), ← MulChar.inv_apply']

theorem euler_sum_inverse {K : Type*} [Field K] (A : MulChar F K)
    (t : F) (ht : t ≠ 0) :
    actualEulerT A t = actualEulerT A⁻¹ t := by
  rw [actualEulerT_eq_neg_S,actualEulerT_eq_neg_S]
  congr 1
  unfold actualEulerS
  simp_rw [← actualEuler_integrand]
  apply Fintype.sum_equiv (inversionPerm t ht)
  intro x
  change A (GPRVInversionChart.eulerRatio t x) =
    A⁻¹ (GPRVInversionChart.eulerRatio t ((t*x)⁻¹))
  simpa using (inverse_integrand A⁻¹ t ht x).symm

variable (N : ℕ) [NeZero N]

theorem conjugation_character_value (A : MulChar F (full N)) (hA : A^N = 1)
    (x : F) : conjugation N (A x) = A⁻¹ x := by
  by_cases hx : x = 0
  · subst x
    rw [MulChar.map_zero, MulChar.map_zero, map_zero]
  have hp := actualChar_root_value A N hA x hx
  obtain ⟨m,_,hm⟩ := (root_primitive N).eq_pow_of_pow_eq_one hp
  have ha : A x⁻¹ = (A x)⁻¹ := by
    have hz : A x ≠ 0 := by
      intro hz
      rw [hz, zero_pow (NeZero.ne N)] at hp
      exact zero_ne_one hp
    calc
      A x⁻¹ = 1 / A x := (eq_div_iff hz).mpr (by
        rw [← map_mul, inv_mul_cancel₀ hx, map_one])
      _ = (A x)⁻¹ := one_div _
  rw [MulChar.inv_apply', ha, ← hm, map_pow, conjugation_root, inv_pow]

theorem euler_trace_fixed (A : MulChar F (full N)) (hA : A^N = 1)
    (t : F) (ht : t ≠ 0) :
    conjugation N (actualEulerT A t) = actualEulerT A t := by
  classical
  unfold actualEulerT
  rw [map_neg,map_sum]
  simp_rw [conjugation_character_value N A hA]
  change actualEulerT A⁻¹ t = actualEulerT A t
  exact (euler_sum_inverse A t ht).symm

theorem euler_trace_mem_real (A : MulChar F (full N)) (hA : A^N = 1)
    (t : F) (ht : t ≠ 0) :
    (↑(actualEulerT A t : full N) : Qbar) ∈ real N :=
  (conjugation_fixed_iff N _).mp (euler_trace_fixed N A hA t ht)

end
end PaperIII.EulerTraceRealField
