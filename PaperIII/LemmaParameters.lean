import PaperIII.GeneralBlock
import PaperIII.GaussNormalization
/-! Numerical components of lem:symmetric-gprv-direct and
lem:BCM-GPRV-normalization. Stabilizer argument adapted from
AxiomProver Monodromy/Matrices.lean. -/
namespace PaperIII.LemmaParameters
noncomputable section
theorem symmetric_stabilizer {N : ℕ} (m h : (ZMod N)ˣ) :
    ({(h : ZMod N)*m, -((h : ZMod N)*m)} : Set (ZMod N)) =
      {(m : ZMod N), -(m : ZMod N)} ↔ h = 1 ∨ h = -1 := by
  constructor
  · intro hs
    have hm : (h : ZMod N)*m ∈ ({(m : ZMod N), -(m : ZMod N)} : Set (ZMod N)) := by
      rw [← hs]; exact Set.mem_insert _ _
    rcases hm with h1 | h1
    · left
      apply Units.ext
      rw [Units.val_one]
      exact (Units.mul_left_inj m).1 (by rw [h1,one_mul])
    · right
      apply Units.ext
      rw [Units.val_neg,Units.val_one]
      exact (Units.mul_left_inj m).1 (by rw [h1,neg_one_mul])
  · rintro (rfl | rfl)
    · simp
    · simp [Set.pair_comm]

theorem symmetric_euler_exponents (N m : ℕ) (hN : 0 < N) :
    let a : ℚ := (m : ℚ)/N
    (1-(1-a))*(N:ℚ) = m ∧
      ((1-a)+1-1)*(N:ℚ) = (N:ℚ)-m ∧
      (1+a-1)*(N:ℚ) = m ∧ (1-1:ℚ)*(N:ℚ) = 0 := by
  dsimp
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp <;> ring <;> simp

variable {F K : Type*} [Field F] [Fintype F] [Field K]
def indexedGauss (omega : MulChar F K) (psi : AddChar F K) (j : ℤ) : K :=
    gaussSum (omega^j) psi

theorem indexedGauss_period (omega : MulChar F K) (psi : AddChar F K) (n : ℕ)
    (h : omega^n = 1) (j : ℤ) :
    indexedGauss omega psi (j-(n:ℤ)) = indexedGauss omega psi j := by
  unfold indexedGauss
  rw [zpow_sub, zpow_natCast, h, inv_one, mul_one]

theorem level_three_lower_factors (omega : MulChar F K) (psi : AddChar F K)
    (n : ℕ) (h : omega^n = 1) (j : ℤ) :
    indexedGauss omega psi (-j-(n:ℤ))^2 = indexedGauss omega psi (-j)^2 ∧
    indexedGauss omega psi (-(n:ℤ))^2 = indexedGauss omega psi 0^2 := by
  constructor
  · rw [indexedGauss_period omega psi n h (-j)]
  · simpa only [zero_sub] using congrArg (fun x : K => x^2)
      (indexedGauss_period omega psi n h 0)
end
end PaperIII.LemmaParameters
