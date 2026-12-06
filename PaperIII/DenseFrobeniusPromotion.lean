import PaperIII.ComparisonIntegration
import Mathlib.Topology.Separation.Hausdorff
/-! The topological step of Chebotarev comparison: equality on the
dense union of conjugacy classes extends by continuity, also for
infinite-image compatible systems. Actual arithmetic density is not
postulated as a Lean axiom and remains a separate obligation. -/
namespace PaperIII.DenseFrobeniusPromotion
open Matrix
noncomputable section
variable {G k : Type*} [Group G] [TopologicalSpace G]
  [Field k] [TopologicalSpace k] [T2Space k]

def conjugates (S : Set G) : Set G :=
  {g | ∃ f ∈ S, ∃ h : G, g = h*f*h⁻¹}

theorem dense_class_functions (S : Set G) (hS : Dense (conjugates S))
    (f g : G → k) (hf : Continuous f) (hg : Continuous g)
    (hfclass : ∀ x h, f (h*x*h⁻¹) = f x)
    (hgclass : ∀ x h, g (h*x*h⁻¹) = g x)
    (he : ∀ x ∈ S, f x = g x) : f = g := by
  apply Continuous.ext_on hS hf hg
  rintro x ⟨y,hy,h,rfl⟩
  rw [hfclass,hgclass,he y hy]

theorem dense_residual_iso (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (S : Set G) (hS : Dense (conjugates S)) (h2 : (2:k) ≠ 0)
    (hr : Continuous (fun g => (r g).trace)) (hs : Continuous (fun g => (s g).trace))
    (hrc : ∀ x h, (r (h*x*h⁻¹)).trace = (r x).trace)
    (hsc : ∀ x h, (s (h*x*h⁻¹)).trace = (s x).trace)
    (ht : ∀ g ∈ S, (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  have he := dense_class_functions S hS _ _ hr hs hrc hsc ht
  apply ComparisonIntegration.rank_two_matrix_charpoly_iso
  intro g
  exact residual_charpoly_of_joint_image_trace r s h2 (congrFun he) g

theorem dense_compatible_promotion {E I : Type*} [Field E]
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, T2Space (K i)]
    (iota : ∀ i, E →+* K i)
    (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (K i))
    (S : Set G) (hS : Dense (conjugates S)) (P Q : G → Polynomial E) (i₀ : I)
    (hr : CompatiblePromotion.CompatiblePolynomials iota r S P)
    (hs : CompatiblePromotion.CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly)
    (h2 : ∀ i, (2:K i) ≠ 0)
    (hrt : ∀ i, Continuous (fun g => (r i g).trace))
    (hst : ∀ i, Continuous (fun g => (s i g).trace))
    (hrc : ∀ i x h, (r i (h*x*h⁻¹)).trace = (r i x).trace)
    (hsc : ∀ i x h, (s i (h*x*h⁻¹)).trace = (s i x).trace)
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) := by
  intro i
  exact dense_residual_iso (r i) (s i) S hS (h2 i) (hrt i) (hst i) (hrc i) (hsc i)
    (CompatiblePromotion.promote_frobenius_traces iota r s S P Q i₀ hr hs h₀ i)

end
end PaperIII.DenseFrobeniusPromotion
