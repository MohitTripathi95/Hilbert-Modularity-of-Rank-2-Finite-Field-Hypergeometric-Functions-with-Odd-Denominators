import PaperIII.ExternalPrimeTracePromotion

/-! Revised Lemma 2.9: compare the two compatible systems at their own
finite exceptional sets, and use a single finite normal quotient for
the algebraic twist. The input s is the attached eigenform system;
constructing it in Lean from Hilbert modular forms is still separate. -/
namespace PaperIII.ExternalRevisedPromotion
open NumberField AbsoluteGaloisQuotients ExternalChebotarevBridge
open AlgebraicTracePromotion ExternalPrimeTracePromotion
noncomputable section
set_option maxHeartbeats 5000000
variable {K E I : Type*} [Field K] [NumberField K] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

theorem promote_finite_twist_separate_bad_sets
    (ι : ∀ i, E →+* C i)
    (j : FiniteNormal K)
    (ν : (extension K j ≃ₐ[K] extension K j) →* Eˣ)
    (r s : ∀ i, AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (i₀ : I) (badR badS : I → Set (Ideal (𝓞 K)))
    (hR : ∀ i, (badR i).Finite) (hS : ∀ i, (badS i).Finite)
    (T A : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∉ badR i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).trace = ι i (T p))
    (hs : ∀ i p, p ∉ badS i → p.IsPrime →
      (s i (chosenArithmeticFrobenius p)).trace = ι i (A p))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))]
    (h₀ : MatchesAt ι (ν.comp (restriction K j)) r s i₀) :
    ∀ i, MatchesAt ι (ν.comp (restriction K j)) r s i := by
  have hη : Continuous (ν.comp (restriction K j)) := by
    have hν : Continuous ν := continuous_of_discreteTopology
    exact hν.comp (InfiniteGalois.restrictNormalHom_continuous (extension K j))
  apply promote_actual_prime_traces ι _ hη r s i₀
    (fun i => badR i ∪ badS i) (fun i => (hR i).union (hS i)) T A
    _ _ hrt hst h₀
  · intro i p hp hprime
    exact hr i p (fun h => hp (Or.inl h)) hprime
  · intro i p hp hprime
    exact hs i p (fun h => hp (Or.inr h)) hprime

end
end PaperIII.ExternalRevisedPromotion
