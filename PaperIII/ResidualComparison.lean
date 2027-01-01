import PaperIII.Arithmetic

/-! Step 5 of prop:Euler-direct-congruence.
Rank-two trace/determinant and finite quotient conjugacy comparison.
Actual Frobenius density, GPRV trace comparison and Brauer--Nesbitt
remain required before residual semisimplification is certified. -/
namespace PaperIII
open Matrix
variable {k : Type*} [Field k]

theorem matrix_two_trace_det (A : Matrix (Fin 2) (Fin 2) k) :
    2 * A.det = A.trace^2 - (A*A).trace := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem matrix_two_det_eq_of_traces (A B : Matrix (Fin 2) (Fin 2) k)
    (h2 : (2 : k) ≠ 0) (ht : A.trace = B.trace)
    (hs : (A*A).trace = (B*B).trace) : A.det = B.det := by
  have ha := matrix_two_trace_det A
  have hb := matrix_two_trace_det B
  rw [ht,hs,← hb] at ha
  exact mul_left_cancel₀ h2 ha

variable {G : Type*} [Group G]

/-- Character invariance under conjugation for actual matrix representations. -/
theorem matrix_rep_trace_conj (rho : G →* Matrix (Fin 2) (Fin 2) k) (g h : G) :
    (rho (h*g*h⁻¹)).trace = (rho g).trace := by
  simp only [map_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Once Frobenius images meet every conjugacy class of a common finite
quotient, agreement on those images forces equality of full traces.
The arithmetic density premise is explicit and not yet discharged. -/
theorem residual_trace_of_class_coverage
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) k)
    (S : Set G) (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G, g = h*f*h⁻¹)
    (htrace : ∀ f ∈ S, (rho f).trace = (sigma f).trace) :
    ∀ g : G, (rho g).trace = (sigma g).trace := by
  intro g
  obtain ⟨f,hf,h,rfl⟩ := hcover g
  rw [matrix_rep_trace_conj, matrix_rep_trace_conj, htrace f hf]

/-- For odd residual characteristic, full trace equality determines
both coefficients of the rank-two characteristic polynomial. -/
theorem residual_rank_two_coefficients
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) k)
    (h2 : (2 : k) ≠ 0)
    (ht : ∀ g : G, (rho g).trace = (sigma g).trace) :
    ∀ g : G, (rho g).trace = (sigma g).trace ∧ (rho g).det = (sigma g).det := by
  intro g
  refine ⟨ht g, matrix_two_det_eq_of_traces _ _ h2 (ht g) ?_⟩
  simpa only [map_mul] using ht (g*g)

end PaperIII
