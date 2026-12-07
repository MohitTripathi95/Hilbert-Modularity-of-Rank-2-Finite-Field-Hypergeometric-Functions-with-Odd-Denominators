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


/-- The actual matrix twist acts on vectors by scalar multiplication
of the original action. -/
theorem twist_matrix_action (r : G →* Matrix (Fin 2) (Fin 2) k)
    (chi : G →* kˣ) (g : G) (v : Fin 2 → k) :
    FinalOddness.matrixRep (TrackCTwists.twist chi r) g v =
      (chi g : k) • FinalOddness.matrixRep r g v := by
  change ((chi g : k) • r g).toLin' v = _
  simp only [Matrix.toLin'_apply, Matrix.smul_mulVec]
  rfl

/-- Twisting by a unit-valued character preserves the entire lattice
of invariant subspaces, not only irreducibility. -/
def twistSubrepresentationOrderIso
    (r : G →* Matrix (Fin 2) (Fin 2) k) (chi : G →* kˣ) :
    Subrepresentation (FinalOddness.matrixRep r) ≃o
      Subrepresentation (FinalOddness.matrixRep (TrackCTwists.twist chi r)) where
  toFun U := {
    toSubmodule := U.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      rw [twist_matrix_action]
      exact U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule g hv) }
  invFun U := {
    toSubmodule := U.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      have hh := U.apply_mem_toSubmodule g hv
      rw [twist_matrix_action] at hh
      have hm := U.toSubmodule.smul_mem ((↑(chi g) : k)⁻¹) hh
      simpa only [smul_smul,inv_mul_cancel₀ (Units.ne_zero (chi g)),one_smul] using hm }
  left_inv U := Subrepresentation.toSubmodule_injective rfl
  right_inv U := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := by intro U W; rfl

theorem twist_semisimple (r : G →* Matrix (Fin 2) (Fin 2) k)
    (chi : G →* kˣ)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)] :
    Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (TrackCTwists.twist chi r)) :=
  (OrderIso.complementedLattice_iff (twistSubrepresentationOrderIso r chi)).mp inferInstance

theorem continuous_twist [IsTopologicalRing k]
    (r : G →* Matrix (Fin 2) (Fin 2) k) (chi : G →* kˣ)
    (hr : Continuous r) (hc : Continuous (fun g => (chi g : k))) :
    Continuous (TrackCTwists.twist chi r) := by
  change Continuous (fun g => (chi g : k) • r g)
  exact hc.smul hr

end
end PaperIII.ArithmeticContinuityAndTwists
