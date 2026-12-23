import PaperIII.ExternalEulerSemisimplification
import PaperIII.LevelFiveCoefficientRealization

/-! Revised Lemma 7.11: actual cofinite arithmetic prime trace descent
over the real cyclotomic field at level five, with the residue-size
restriction. GPRV motivic descent and membership of the actual
motivic trace field in K5 are inputs, not consequences of this module. -/
namespace PaperIII.ExternalRevisedLevelFive
open NumberField ManuscriptFields ActualLevelFiveResidue
open AbsoluteGaloisQuotients ExternalChebotarevBridge ExternalEulerSemisimplification
noncomputable section
attribute [local instance] Ideal.Quotient.field
local instance levelFiveNumberField : NumberField (real 5) := ⟨⟩
set_option maxHeartbeats 6000000

theorem level_five_cofinite_residue_model
    (E : IntermediateField ℚ Qbar) [NumberField E] (he : E ≤ real 5)
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver primeThree]
    {L : Type*} [Field L] [Fintype L] [Algebra ((𝓞 E) ⧸ P) L]
    [FiniteDimensional ((𝓞 E) ⧸ P) L] [IsGalois ((𝓞 E) ⧸ P) L]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : AbsGal (real 5) →* Matrix (Fin 2) (Fin 2) L)
    (hr : Continuous r) (ha : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (bad : Set (Ideal (𝓞 (real 5)))) (hbad : bad.Finite)
    (ht : ∀ p ∉ bad, p.IsPrime → ∃ a : (𝓞 E) ⧸ P,
      HasUnramifiedTrace r p (algebraMap ((𝓞 E) ⧸ P) L a)) :
    (Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9) ∧
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L))
      (s : AbsGal (real 5) →* Matrix (Fin 2) (Fin 2) ((𝓞 E) ⧸ P)),
      ∀ g, (s g).map (algebraMap ((𝓞 E) ⧸ P) L) =
        LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
  refine ⟨LevelFiveCoefficientRealization.residue_card_of_trace_containment E he P,?_⟩
  have hp : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot primeThree_ne_bot P
  letI : Finite ((𝓞 E) ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hp
  letI : Fintype ((𝓞 E) ⧸ P) := Fintype.ofFinite _
  have h3 : (3 : (𝓞 E) ⧸ P) = 0 := by
    have h : Ideal.Quotient.mk P (algebraMap ℤ (𝓞 E) (3:ℤ)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((P.mem_of_liesOver primeThree (3:ℤ)).mp (Ideal.mem_span_singleton_self _))
    simpa only [map_ofNat] using h
  have h2 : (2 : (𝓞 E) ⧸ P) ≠ 0 := by
    intro hz
    have h : (1 : (𝓞 E) ⧸ P) = 0 := by linear_combination h3 - hz
    exact one_ne_zero h
  apply LevelFiveDescent.level_five_residual_model r hr h2 ha
    (chosenFrobeniusSet badᶜ) (chosen_frobenius_dense _ (cofinite_dirichlet_density bad hbad))
  rintro g ⟨p,hp,hpr,rfl⟩
  obtain ⟨a,ha⟩ := ht p hp hpr
  exact ⟨a,(unramified_trace_eq_arithmetic r p hpr _ ha).symm⟩

end
end PaperIII.ExternalRevisedLevelFive
