import PaperIII.ActualEuler

/-! Step 2 of prop:Euler-direct-congruence.
The coefficient field has characteristic zero; no Fourier division is
used in the integral reduction. -/
namespace PaperIII
noncomputable section
open scoped BigOperators
variable {F K : Type*} [Field F] [Fintype F] [Field K]

/-- The zero-extended inverse character omits t=0 automatically. -/
def actualEulerFourier (A phi : MulChar F K) : K :=
  ∑ t : F, actualEulerS A t * phi⁻¹ t

theorem eulerFourier_inner (A phi : MulChar F K) (x : F) (hx : x ≠ 0) :
    (∑ t : F, A (1-t*x) * phi⁻¹ t) =
      phi x * jacobiSum phi⁻¹ A := by
  let e : F ≃ F :=
    { toFun := fun z => z / x
      invFun := fun t => t * x
      left_inv := fun z => by simp [div_mul_cancel₀ _ hx]
      right_inv := fun t => by simp [mul_div_cancel_right₀ _ hx] }
  have h := e.sum_comp (fun t : F => A (1-t*x) * phi⁻¹ t)
  rw [← h]
  unfold jacobiSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change A (1-z/x*x) * phi⁻¹ (z/x) = phi x * (phi⁻¹ z * A (1-z))
  have hinv : phi⁻¹ x⁻¹ = phi x := by
    rw [MulChar.inv_apply', inv_inv]
  rw [div_mul_cancel₀ _ hx, div_eq_mul_inv, map_mul, hinv]
  ring

/-- All Fourier coefficients, including the trivial index and the two
exceptional indices, are products of actual Mathlib Jacobi sums. -/
theorem actualEulerFourier_jacobi (A phi : MulChar F K) :
    actualEulerFourier A phi =
      jacobiSum (A*phi) A⁻¹ * jacobiSum phi⁻¹ A := by
  classical
  unfold actualEulerFourier actualEulerS
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold jacobiSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · subst x
    simp [MulChar.map_zero, MulChar.mul_apply]
  · calc
      (∑ t : F, A x * A⁻¹ (1-x) * A (1-t*x) * phi⁻¹ t) =
          A x * A⁻¹ (1-x) * (∑ t : F, A (1-t*x) * phi⁻¹ t) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = (A x * phi x * A⁻¹ (1-x)) *
          (∑ z : F, phi⁻¹ z * A (1-z)) := by
            rw [eulerFourier_inner A phi x hx]
            unfold jacobiSum
            ring
      _ = _ := by rw [MulChar.mul_apply]

/-- Fourier inversion with the explicitly displayed full orthogonality
identity. The identification of the full character group of F_q with
the q-1 powers of its generator remains a separate prerequisite. -/
theorem actualEulerFourier_inversion [DecidableEq F] [Fintype (MulChar F K)] [CharZero K]
    (A : MulChar F K) (t : F) (ht : t ≠ 0)
    (hortho : ∀ u : F,
      (∑ phi : MulChar F K, phi⁻¹ u * phi t) =
        if u = t then (Fintype.card F : K)-1 else 0) :
    actualEulerS A t =
      (∑ phi : MulChar F K,
        jacobiSum (A*phi) A⁻¹ * jacobiSum phi⁻¹ A * phi t) /
          ((Fintype.card F : K)-1) := by
  classical
  have hcard : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
  have hq : (Fintype.card F : K)-1 ≠ 0 := by
    intro h
    have hc : (Fintype.card F : K) = 1 := sub_eq_zero.mp h
    exact (ne_of_gt hcard) (by exact_mod_cast hc)
  apply (eq_div_iff hq).2
  simp_rw [← actualEulerFourier_jacobi, actualEulerFourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hortho]
  simp [mul_ite]

end
end PaperIII
