import PaperIII.ResidualComparison

/-! Campaign D: the precise finite joint-image comparison needed after
Chebotarev. This is algebraic infrastructure; neither arithmetic
Chebotarev nor Brauer--Nesbitt is asserted as a proved result here. -/
namespace PaperIII
open Matrix
variable {k : Type*} [Field k] {G : Type*} [Group G]

/-- Coverage is required only in the joint residual image, not in the
whole infinite absolute Galois group. -/
theorem residual_joint_image_trace
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      rho g = rho (h*f*h⁻¹) ∧ sigma g = sigma (h*f*h⁻¹))
    (htrace : ∀ f ∈ S, (rho f).trace = (sigma f).trace) :
    ∀ g : G, (rho g).trace = (sigma g).trace := by
  intro g
  obtain ⟨f,hf,h,hr,hs⟩ := hcover g
  rw [hr,hs,matrix_rep_trace_conj,matrix_rep_trace_conj,htrace f hf]

/-- Actual polynomial equality, not merely a pair of scalar identities. -/
theorem residual_charpoly_of_joint_image_trace
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) k)
    (h2 : (2 : k) ≠ 0) (ht : ∀ g : G, (rho g).trace = (sigma g).trace) :
    ∀ g : G, (rho g).charpoly = (sigma g).charpoly := by
  intro g
  obtain ⟨htr,hd⟩ := residual_rank_two_coefficients rho sigma h2 ht g
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr,hd]

/-- The output of the finite-image Chebotarev comparison is exactly the
characteristic-polynomial hypothesis for Brauer--Nesbitt. -/
theorem residual_charpoly_of_frobenius_coverage
    (rho sigma : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (h2 : (2 : k) ≠ 0)
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      rho g = rho (h*f*h⁻¹) ∧ sigma g = sigma (h*f*h⁻¹))
    (htrace : ∀ f ∈ S, (rho f).trace = (sigma f).trace) :
    ∀ g : G, (rho g).charpoly = (sigma g).charpoly :=
  residual_charpoly_of_joint_image_trace rho sigma h2
    (residual_joint_image_trace rho sigma S hcover htrace)

end PaperIII
