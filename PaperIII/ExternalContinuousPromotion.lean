import PaperIII.ExternalChebotarevBridge
import PaperIII.FiniteAlgebraicCharacter

/-! Lemma 32 with the already replayed arithmetic Chebotarev proof.
The algebraic character is given globally, and its finite normal
quotient is constructed by continuity. The two compatible systems
are the input systems; identification of the second with the actual
Hilbert eigenform system is a distinct manuscript correspondence. -/
namespace PaperIII.ExternalContinuousPromotion
open NumberField AbsoluteGaloisQuotients ExternalChebotarevBridge
noncomputable section
set_option maxHeartbeats 5000000
variable {K E I : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

def realizedCharacter (nu : AbsGal K →* Eˣ) {i : I} (iota : E →+* C i) :
    AbsGal K →* (C i)ˣ :=
  (Units.map iota).comp nu

theorem global_character_finite_promotion
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (nu : AbsGal K →* Eˣ) (hnu : Continuous nu)
    (i₀ : I) (bad : I → Set (Ideal (𝓞 K))) (hbad : ∀ i, (bad i).Finite)
    (P : Ideal (𝓞 K) → Polynomial E) (A B : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∉ bad i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i))
    (hs : ∀ i p, p ∉ bad i → p.IsPrime →
      (s i (chosenArithmeticFrobenius p)).trace = iota i (A p) ∧
      (s i (chosenArithmeticFrobenius p)).det = iota i (B p))
    (h₀ : Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist
        (realizedCharacter nu (iota i₀)) (s i₀)))))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist
        (realizedCharacter nu (iota i)) (s i)))) := by
  obtain ⟨j,nu_j,hfactor⟩ := FiniteAlgebraicCharacter.finite_character_factors K E nu hnu
  have hreal (i : I) : realizedCharacter nu (iota i) = finiteCharacterRealization j nu_j (iota i) := by
    unfold realizedCharacter finiteCharacterRealization
    rw [hfactor]
  rw [hreal] at h₀
  intro i
  rw [hreal]
  exact manuscript32_common_finite_character iota r s j nu_j i₀ bad hbad P A B hr hs
    h₀ hrt hst i

end
end PaperIII.ExternalContinuousPromotion
