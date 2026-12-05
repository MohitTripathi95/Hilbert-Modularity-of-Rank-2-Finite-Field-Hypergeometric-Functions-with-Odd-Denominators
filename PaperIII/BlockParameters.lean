import PaperIII.Arithmetic

/-! Prerequisites for the active manuscript lemma, `lem:generalblock`.
The parameter definitions and genericity strategy are informed by
AxiomProver's prime-denominator library, Hypergeometric/Parameters.lean.
The present edge transport is for arbitrary complete blocks. -/
namespace PaperIII

set_option autoImplicit false

/-- Primitivity passes from a source denominator L*d to the transported
target numerator satisfying the defining congruence modulo d. -/
theorem edge_coprime (L d m b : ℕ)
    (hprim : m.Coprime (L * d))
    (hm : m % d = (L * b) % d) : b.Coprime d := by
  have hd : d ∣ L * d := ⟨L, Nat.mul_comm L d⟩
  have hmd : m.Coprime d := hprim.coprime_dvd_right hd
  have hg : Nat.gcd m d = Nat.gcd (L * b) d := by
    calc
      Nat.gcd m d = Nat.gcd (m % d) d := by
        rw [Nat.gcd_comm m d, Nat.gcd_rec d m]
      _ = Nat.gcd ((L * b) % d) d := by rw [hm]
      _ = Nat.gcd (L * b) d := by
        rw [Nat.gcd_comm (L * b) d, Nat.gcd_rec d (L * b)]
  have hprod : (L * b).Coprime d := by
    change Nat.gcd (L * b) d = 1
    rw [← hg]
    exact hmd
  exact hprod.coprime_dvd_left (show b ∣ L * b from ⟨L, Nat.mul_comm L b⟩)

/-- The modular transport gives an integer witness for the difference
between the two upper rational parameters. -/
theorem edge_parameter_transport (L d m b : ℕ) (hL : L ≠ 0)
    (hd : d ≠ 0) (hm : m % d = (L * b) % d) :
    ∃ c : ℤ, (m : ℚ) / ((L : ℚ) * d) - (b : ℚ) / d =
      (c : ℚ) / L := by
  let c : ℤ := (m / d : ℕ) - (((L * b) / d : ℕ) : ℤ)
  have h₁ : ((m % d : ℕ) : ℚ) + (d : ℚ) * ((m / d : ℕ) : ℚ) = m := by
    exact_mod_cast Nat.mod_add_div m d
  have h₂ : (((L * b) % d : ℕ) : ℚ) +
      (d : ℚ) * ((((L * b) / d : ℕ)) : ℚ) = (L : ℚ) * b := by
    exact_mod_cast Nat.mod_add_div (L * b) d
  have hdiff : (m : ℚ) - (L : ℚ) * b = (c : ℚ) * d := by
    rw [hm] at h₁
    simp only [c, Int.cast_sub, Int.cast_natCast]
    linear_combination h₁.symm - h₂.symm
  exact ⟨c, block_parameter_difference L d m b c
    (by exact_mod_cast hL) (by exact_mod_cast hd) hdiff⟩

/-- Both upper rational parameters lie strictly between zero and one.
This is a prerequisite for genericity modulo the integers. -/
theorem primitive_parameters_interval (N m : ℕ) (hm : 0 < m)
    (hmN : m < N) :
    0 < (m : ℚ) / N ∧ (m : ℚ) / N < 1 ∧
    0 < 1 - (m : ℚ) / N ∧ 1 - (m : ℚ) / N < 1 := by
  have hN : (0 : ℚ) < N := by exact_mod_cast (lt_trans hm hmN)
  have h₀ : 0 < (m : ℚ) / N := div_pos (by exact_mod_cast hm) hN
  have h₁ : (m : ℚ) / N < 1 := (div_lt_one hN).mpr (by exact_mod_cast hmN)
  exact ⟨h₀, h₁, by linarith, by linarith⟩

end PaperIII
