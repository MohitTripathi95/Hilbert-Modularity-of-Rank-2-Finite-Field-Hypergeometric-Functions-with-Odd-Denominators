import PaperIII.NearTermBetti
import PaperIII.PriorityOddness
/-! Manuscript lemma 71, lines 3559–3588. The rational Betti matrix,
its complexification, the two Hodge summands and the Betti--etale
intertwiner are data of the conditional lemma. Comparison is allowed
up to arbitrary invertible change of etale basis. -/
namespace PaperIII.Manuscript71
open Matrix
noncomputable section
variable {I G L : Type*} [Group G] [Field L]

theorem betti_oddness
    (il : ℚ →+* L) (rho : G →* Matrix (Fin 2) (Fin 2) L)
    (c : I → G) (B : I → Matrix (Fin 2) (Fin 2) ℚ)
    (F : I → Module.End ℂ (Fin 2 → ℂ))
    (b : I → Module.Basis (Fin 2) ℂ (Fin 2 → ℂ))
    (P Q : I → Submodule ℂ (Fin 2 → ℂ))
    (S : I → Matrix (Fin 2) (Fin 2) L)
    (hS : ∀ v, IsUnit (S v).det)
    (hB : ∀ v, rho (c v) = S v * (B v).map il * (S v)⁻¹)
    (hcomp : ∀ v, LinearMap.toMatrix (b v) (b v) (F v) = (B v).map (algebraMap ℚ ℂ))
    (hF : ∀ v, F v * F v = 1)
    (hPQ : ∀ v, Disjoint (P v) (Q v))
    (hSwap : ∀ v u, u ∈ P v → F v u ∈ Q v)
    (hne : ∀ v, ∃ u ∈ P v, u ≠ 0) :
    ∀ v, (rho (c v)).det = -1 := by
  intro v
  obtain ⟨u,hu,hun⟩ := hne v
  rw [hB,PriorityOddness.determinant_conjugate_eq _ _ (hS v)]
  exact PriorityBetti.betti_oddness_realization (algebraMap ℚ ℂ) il
    (B v) (F v) (b v) (hcomp v) (hF v) (P v) (Q v) (hPQ v) (hSwap v) u hu hun

theorem betti_oddness_dual_twist
    (rho : G →* Matrix (Fin 2) (Fin 2) L) (c : I → G)
    (hc : ∀ v, c v * c v = 1) (hodd : ∀ v, (rho (c v)).det = -1)
    (chi : G →* Lˣ) :
    ∀ v, ((rho (c v))⁻¹).transpose.det = -1 ∧
      ((chi (c v) : L) • rho (c v)).det = -1 := by
  intro v
  exact NearTermBetti.dual_and_twist_preserve_odd _ (hodd v) _
    (PriorityOddness.involution_scalar_character chi _ (hc v))
end
end PaperIII.Manuscript71
