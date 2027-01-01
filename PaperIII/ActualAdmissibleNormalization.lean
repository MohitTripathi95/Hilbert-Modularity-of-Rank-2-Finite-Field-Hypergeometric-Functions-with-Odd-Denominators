import PaperIII.TrackAMonodromy
import PaperIII.TrackBNormalization
/-! Integral primitive-root trace, generic parameter inequalities and
odd cyclotomic identity. Actual GPRV definition and motive realization
are not replaced by these elementary consequences. -/
namespace PaperIII.ActualAdmissibleNormalization
noncomputable section
variable {K : Type*} [Field K]

theorem nonintegral_upper_parameters (N m : ℕ) (hm : 0 < m) (hmN : m < N) :
    0 < (m:ℚ)/N ∧ (m:ℚ)/N < 1 ∧
    0 < 1-(m:ℚ)/N ∧ 1-(m:ℚ)/N < 1 := by
  have hN : (0:ℚ) < N := by exact_mod_cast (lt_trans hm hmN)
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hmN' : (m:ℚ) < N := by exact_mod_cast hmN
  have h0 : 0 < (m:ℚ)/N := div_pos hm' hN
  have h1 : (m:ℚ)/N < 1 := (div_lt_iff₀ hN).2 (by simpa using hmN')
  exact ⟨h0,h1,by linarith,by linarith⟩

theorem odd_root_double_field_identity [CharZero K] {N : ℕ} (hN : 0 < N)
    (ho : Odd N) {w : K} (hw : IsPrimitiveRoot w (2*N)) :
    w = -((w^2)^((N+1)/2)) := by
  have hs : (w^N)^2 = 1 := by rw [← pow_mul,Nat.mul_comm]; exact hw.pow_eq_one
  have hn : w^N ≠ 1 := by
    intro h
    have hh := Nat.le_of_dvd hN (hw.dvd_of_pow_eq_one N h)
    omega
  have he : w^N = -1 := by
    have hz : (w^N-1)*(w^N+1) = 0 := by linear_combination hs
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn))
  have hd : 2*((N+1)/2) = N+1 := by
    obtain ⟨j,hj⟩ := ho
    omega
  rw [← pow_mul,hd,pow_succ,he,neg_one_mul,neg_neg]

theorem primitive_triple_trace_integral [CharZero K] {N m : ℕ}
    (hN : 0 < N) {z : K} (hz : IsPrimitiveRoot z N) :
    IsIntegral ℤ (z^m + z⁻¹^m) := by
  have h1 : IsIntegral ℤ z := hz.isIntegral hN
  have h2 : IsIntegral ℤ z⁻¹ := hz.inv.isIntegral hN
  exact (h1.pow m).add (h2.pow m)

end
end PaperIII.ActualAdmissibleNormalization
