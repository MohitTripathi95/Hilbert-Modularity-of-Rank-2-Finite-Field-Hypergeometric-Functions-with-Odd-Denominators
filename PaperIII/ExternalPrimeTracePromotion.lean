import PaperIII.ExternalEulerSemisimplification
import PaperIII.AlgebraicTracePromotion

/-! Characteristic-zero promotion at the actual arithmetic primes from
compatible trace values alone. No artificial determinant hypothesis or
finite quotient of the characteristic-zero representations is needed.
The identification of the input compatible system with the attached
Hilbert eigenform representations remains a separate obligation. -/
namespace PaperIII.ExternalPrimeTracePromotion
open NumberField AbsoluteGaloisQuotients ExternalChebotarevBridge
open ExternalEulerSemisimplification AlgebraicTracePromotion ArithmeticContinuityAndTwists
noncomputable section
set_option maxHeartbeats 5000000
variable {K E I : Type*} [Field K] [NumberField K] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

theorem promote_actual_prime_traces
    (ι : ∀ i, E →+* C i) (η : AbsGal K →* Eˣ) (hη : Continuous η)
    (r s : ∀ i, AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (i₀ : I) (bad : I → Set (Ideal (𝓞 K))) (hbad : ∀ i, (bad i).Finite)
    (T A : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∉ bad i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).trace = ι i (T p))
    (hs : ∀ i p, p ∉ bad i → p.IsPrime →
      (s i (chosenArithmeticFrobenius p)).trace = ι i (A p))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))]
    (h₀ : MatchesAt ι η r s i₀) : ∀ i, MatchesAt ι η r s i := by
  unfold MatchesAt at h₀ ⊢
  obtain ⟨e⟩ := h₀
  intro i
  let D : Set (Ideal (𝓞 K)) := (bad i ∪ bad i₀)ᶜ
  have hd := cofinite_dirichlet_density (bad i ∪ bad i₀) ((hbad i).union (hbad i₀))
  letI := twist_semisimple (s i) (placeCharacter ι η i)
  apply dense_frobenius_comparison (r i) (TrackCTwists.twist (placeCharacter ι η i) (s i))
    (chosenFrobeniusSet D) (chosen_frobenius_dense D hd) (by norm_num) (hrt i)
    (continuous_twist (s i) (placeCharacter ι η i) (hst i) (continuous_placeCharacter ι η hη i))
  rintro g ⟨p,hp,hpr,rfl⟩
  have hgood : p ∉ bad i := fun h => hp (Or.inl h)
  have hgood₀ : p ∉ bad i₀ := fun h => hp (Or.inr h)
  have h : (r i₀ (chosenArithmeticFrobenius p)).trace =
      (TrackCTwists.twist (placeCharacter ι η i₀) (s i₀) (chosenArithmeticFrobenius p)).trace := by
    rw [← ComparisonIntegration.matrix_character, ← ComparisonIntegration.matrix_character]
    exact congrFun (Representation.char_iso e) _
  rw [hr i₀ p hgood₀ hpr, TrackCTwists.twist_trace, placeCharacter_value,
    hs i₀ p hgood₀ hpr, ← map_mul] at h
  have he : T p = (η (chosenArithmeticFrobenius p) : E) * A p := (ι i₀).injective h
  rw [hr i p hgood hpr, he, map_mul, TrackCTwists.twist_trace, placeCharacter_value,
    hs i p hgood hpr]

end
end PaperIII.ExternalPrimeTracePromotion
