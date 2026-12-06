import PaperIII.SharedBrauerNesbitt
import PaperIII.FrobeniusComparison
import PaperIII.FinalOddness
/-! Lemma 9: use the same finite joint-image coverage for both
representations. The genuinely arithmetic Chebotarev premise is
explicit. The irreducible case of the algebraic comparison uses
the shared Jacobson-density proof, not character orthogonality. -/
namespace PaperIII.ResidualTraceCampaign
open Matrix
noncomputable section
variable {k G : Type*} [Field k] [Group G]

theorem frobenius_irreducible_iso
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G) (h2 : (2:k) ≠ 0)
    [Representation.IsIrreducible (FinalOddness.matrixRep r)]
    [Representation.IsIrreducible (FinalOddness.matrixRep s)]
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      r g = r (h*f*h⁻¹) ∧ s g = s (h*f*h⁻¹))
    (ht : ∀ f ∈ S, (r f).trace = (s f).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply SharedBrauerNesbitt.irreducible_trace_iso
  · simpa using h2
  · intro g
    change LinearMap.trace k _ ((r g).toLin') =
      LinearMap.trace k _ ((s g).toLin')
    rw [Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq]
    exact residual_joint_image_trace r s S hcover ht g

theorem frobenius_coefficients
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G) (h2 : (2:k) ≠ 0)
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      r g = r (h*f*h⁻¹) ∧ s g = s (h*f*h⁻¹))
    (ht : ∀ f ∈ S, (r f).trace = (s f).trace) :
    ∀ g, (r g).trace = (s g).trace ∧ (r g).det = (s g).det ∧
      (r g).charpoly = (s g).charpoly := by
  intro g
  have h := residual_joint_image_trace r s S hcover ht
  exact ⟨h g,(residual_rank_two_coefficients r s h2 h g).2,
    residual_charpoly_of_joint_image_trace r s h2 h g⟩

end
end PaperIII.ResidualTraceCampaign
