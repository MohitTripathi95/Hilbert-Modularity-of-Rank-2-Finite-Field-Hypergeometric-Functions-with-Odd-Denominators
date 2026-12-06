import PaperIII.DenseFrobeniusPromotion
import PaperIII.TrackCTwists
/-! Remove the separate class-function hypotheses and supply the
actual trace continuity of matrix representations. Also construct
the common coefficient-polynomial formula for a scalar twist.
The arithmetic Chebotarev proof is replayed separately at a pinned
external revision; the profinite and automorphic identifications
remain to be integrated. -/
namespace PaperIII.ArithmeticContinuityAndTwists
open Matrix
noncomputable section
variable {G k : Type*} [Group G] [TopologicalSpace G]
  [Field k] [TopologicalSpace k] [T2Space k] [ContinuousAdd k]

theorem continuous_matrix_trace (r : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : Continuous r) : Continuous (fun g => (r g).trace) := by
  simp only [Matrix.trace_fin_two]
  fun_prop

theorem dense_frobenius_comparison (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (S : Set G) (hS : Dense (DenseFrobeniusPromotion.conjugates S))
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ g ∈ S, (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :=
  DenseFrobeniusPromotion.dense_residual_iso r s S hS h2
    (continuous_matrix_trace r hr) (continuous_matrix_trace s hs)
    (fun x h => matrix_rep_trace_conj r x h)
    (fun x h => matrix_rep_trace_conj s x h) ht

theorem scalar_twist_charpoly (r : G →* Matrix (Fin 2) (Fin 2) k)
    (chi : G →* kˣ) (g : G) :
    (TrackCTwists.twist chi r g).charpoly =
      Polynomial.X^2 - Polynomial.C ((chi g:k)*(r g).trace)*Polynomial.X +
      Polynomial.C ((chi g:k)^2*(r g).det) := by
  rw [Matrix.charpoly_fin_two,TrackCTwists.twist_det,TrackCTwists.twist_trace]

end
end PaperIII.ArithmeticContinuityAndTwists
