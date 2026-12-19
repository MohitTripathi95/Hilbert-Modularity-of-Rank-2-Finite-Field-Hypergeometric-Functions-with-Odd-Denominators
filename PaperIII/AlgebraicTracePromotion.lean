import PaperIII.AlgebraicTwistPromotion
import PaperIII.FiniteAlgebraicCharacter

/-! Lemma 32 for realized compatible systems. Compare the untwisted
algebraic traces and use the same finite-order character at every place.
The Hilbert eigenform attachment and arithmetic density are inputs to
the application of this theorem. -/
namespace PaperIII.AlgebraicTracePromotion
open ArithmeticContinuityAndTwists
noncomputable section
set_option maxHeartbeats 3000000
variable {G E I : Type*} [Group G] [TopologicalSpace G] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]
  (ι : ∀ i, E →+* C i) (η : G →* Eˣ)

def placeCharacter (i : I) : G →* (C i)ˣ :=
  (Units.map (ι i).toMonoidHom).comp η

theorem placeCharacter_value (i : I) (g : G) :
    (placeCharacter ι η i g : C i) = ι i (η g : E) := rfl

theorem continuous_placeCharacter (hη : Continuous η) (i : I) :
    Continuous (fun g => (placeCharacter ι η i g : C i)) := by
  have h : Continuous (fun x : Eˣ => ι i (x : E)) := continuous_of_discreteTopology
  exact h.comp hη

variable (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (C i))

def MatchesAt (i : I) : Prop :=
  Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
    (FinalOddness.matrixRep (TrackCTwists.twist (placeCharacter ι η i) (s i))))

theorem promote_traces
    (hη : Continuous η) (i₀ : I)
    (S : I → Set G) (hS : ∀ i, Dense (DenseFrobeniusPromotion.conjugates (S i)))
    (T U : G → E)
    (hr : ∀ i g, g ∈ S i →
      (r i g).trace = ι i (T g) ∧ (r i₀ g).trace = ι i₀ (T g))
    (hs : ∀ i g, g ∈ S i →
      (s i g).trace = ι i (U g) ∧ (s i₀ g).trace = ι i₀ (U g))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))]
    (h₀ : MatchesAt ι η r s i₀) : ∀ i, MatchesAt ι η r s i := by
  unfold MatchesAt at h₀ ⊢
  obtain ⟨e⟩ := h₀
  intro i
  letI := twist_semisimple (s i) (placeCharacter ι η i)
  apply dense_frobenius_comparison (r i) (TrackCTwists.twist (placeCharacter ι η i) (s i))
    (S i) (hS i) (by norm_num) (hrt i)
    (continuous_twist (s i) (placeCharacter ι η i) (hst i) (continuous_placeCharacter ι η hη i))
  intro g hg
  have h : (r i₀ g).trace =
      (TrackCTwists.twist (placeCharacter ι η i₀) (s i₀) g).trace := by
    rw [← ComparisonIntegration.matrix_character, ← ComparisonIntegration.matrix_character]
    exact congrFun (Representation.char_iso e) g
  rw [(hr i g hg).2, TrackCTwists.twist_trace, placeCharacter_value, (hs i g hg).2,
    ← map_mul] at h
  have hE : T g = (η g : E) * U g := (ι i₀).injective h
  rw [(hr i g hg).1, hE, map_mul, TrackCTwists.twist_trace, placeCharacter_value,
    (hs i g hg).1]

end
end PaperIII.AlgebraicTracePromotion
