import PaperIII.PriorityBetti
/-! Lemma 71: the conditional Betti comparison at every real place.
Use an arbitrary index type of real places and genuine determinant
comparison for the rational Betti matrix. No motive existence assumed
beyond the hypotheses of the manuscript lemma. -/
namespace PaperIII.NearTermBetti
open Matrix
noncomputable section
variable {I C L G : Type*} [Field C] [Field L] [Group G]
theorem all_real_places_odd
    (ic : ℚ →+* C) (il : ℚ →+* L)
    (rho : G →* Matrix (Fin 2) (Fin 2) L)
    (c : I → G) (B : I → Matrix (Fin 2) (Fin 2) ℚ)
    (F : I → Module.End C (Fin 2 → C))
    (b : I → Module.Basis (Fin 2) C (Fin 2 → C))
    (P Q : I → Submodule C (Fin 2 → C))
    (hB : ∀ v, rho (c v) = (B v).map il)
    (hcomp : ∀ v, LinearMap.toMatrix (b v) (b v) (F v) = (B v).map ic)
    (hF : ∀ v, F v * F v = 1) (hPQ : ∀ v, Disjoint (P v) (Q v))
    (hSwap : ∀ v u, u ∈ P v → F v u ∈ Q v)
    (hne : ∀ v, ∃ u ∈ P v, u ≠ 0) :
    ∀ v, (rho (c v)).det = -1 := by
  intro v
  obtain ⟨u,hu,hun⟩ := hne v
  rw [hB]
  exact PriorityBetti.betti_oddness_realization ic il (B v) (F v) (b v)
    (hcomp v) (hF v) (P v) (Q v) (hPQ v) (hSwap v) u hu hun

theorem dual_and_twist_preserve_odd
    (A : Matrix (Fin 2) (Fin 2) L) (ha : A.det = -1)
    (z : L) (hz : z*z = 1) :
    (A⁻¹).transpose.det = -1 ∧ (z • A).det = -1 := by
  constructor
  · rw [Matrix.det_transpose,Matrix.det_nonsing_inv,ha,Ring.inverse_eq_inv,inv_neg,inv_one]
  · rw [LemmaOddness.determinant_scalar_twist z A hz,ha]
end
end PaperIII.NearTermBetti
