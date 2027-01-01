import PaperIII.EulerEdgeTraceIntegration
import PaperIII.Manuscript20LatticeCompletion
import PaperIII.ArithmeticContinuityAndTwists

/-! Proposition 19: compare semisimplifications of the given residual
representations via the common prime and a conjugacy-dense set.
The motivic trace identities and arithmetic density remain inputs. -/
namespace PaperIII.DenseEulerResidualComparison
open RankTwoSemisimplification Manuscript20LatticeCompletion
open ArithmeticContinuityAndTwists DenseFrobeniusPromotion
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 4000000
variable {G k R : Type*} [Group G] [TopologicalSpace G] [Field k]
  [TopologicalSpace k] [T2Space k] [ContinuousAdd k] [CommRing R]

theorem dense_residual_coefficients
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (hS : Dense (conjugates S)) (h2 : (2:k) ≠ 0)
    (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ g ∈ S, (r g).trace = (s g).trace) :
    ∀ g, (r g).charpoly = (s g).charpoly := by
  have he := dense_class_functions S hS _ _ (continuous_matrix_trace r hr)
    (continuous_matrix_trace s hs) (fun x h => matrix_rep_trace_conj r x h)
    (fun x h => matrix_rep_trace_conj s x h) ht
  exact residual_charpoly_of_joint_image_trace r s h2 (congrFun he)

theorem compare_unsemisimplified_inputs
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    (hp : ∀ g, (r g).charpoly = (s g).charpoly) :
    ∃ rr ss : G →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification (FinalOddness.matrixRep r) (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep s) (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  obtain ⟨rr,hr,hrr⟩ := residual_matrix_semisimplification_exists r
  obtain ⟨ss,hs,hss⟩ := residual_matrix_semisimplification_exists s
  letI := hrr
  letI := hss
  refine ⟨rr,ss,hr,hs,hrr,hss,?_⟩
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr hs
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character,
      Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have h := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using h

theorem common_prime_euler_semisimplifications
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (hS : Dense (conjugates S)) (h2 : (2:k) ≠ 0)
    (hrt : Continuous r) (hst : Continuous s)
    (P : Ideal R) [P.IsMaximal] (red : (R ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : R) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    {F : G → Type*} [∀ g, Field (F g)] [∀ g, Fintype (F g)]
    (chi : ∀ g, MulChar (F g) R) (t : ∀ g, F g)
    (hc : ∀ g ∈ S, chi g ^ (ell^a*d) = 1)
    (hr : ∀ g ∈ S, (r g).trace =
      red (Ideal.Quotient.mk P (actualEulerT (chi g ^ m) (t g))))
    (hs : ∀ g ∈ S, (s g).trace =
      red (Ideal.Quotient.mk P (actualEulerT ((chi g ^ (ell^a))^b) (t g)))) :
    ∃ rr ss : G →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification (FinalOddness.matrixRep r) (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep s) (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  compare_unsemisimplified_inputs r s (dense_residual_coefficients r s S hS h2 hrt hst
    (EulerEdgeTraceIntegration.common_prime_euler_trace r s S P red ell a d m b hell hP hm
      chi t hc hr hs))

end
end PaperIII.DenseEulerResidualComparison
