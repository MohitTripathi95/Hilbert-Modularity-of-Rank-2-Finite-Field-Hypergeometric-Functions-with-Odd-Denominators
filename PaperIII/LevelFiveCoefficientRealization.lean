import PaperIII.LevelFiveTraceGeneratedField
import PaperIII.ActualCyclotomicKernel

/-! Arithmetic conclusions at level five. The actual real field and
its residue field are explicit. The final trace identification and
density remain inputs. -/
namespace PaperIII.LevelFiveCoefficientRealization
open NumberField ManuscriptFields ActualLevelFiveResidue LevelFiveDescent
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 700000

def sqrtGenerator : Qbar := 2 * (zeta 5 + (zeta 5)⁻¹) + 1

theorem sqrtGenerator_sq : sqrtGenerator ^ 2 = 5 := level_five_trace_sqrt

theorem real_five_eq_sqrt_field :
    real 5 = IntermediateField.adjoin ℚ ({sqrtGenerator} : Set Qbar) := by
  let B := IntermediateField.adjoin ℚ ({sqrtGenerator} : Set Qbar)
  have hg : sqrtGenerator ∈ B :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  apply le_antisymm
  · change IntermediateField.adjoin ℚ ({zeta 5 + (zeta 5)⁻¹} : Set Qbar) ≤ B
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    have h : (sqrtGenerator - 1) / 2 = zeta 5 + (zeta 5)⁻¹ := by
      unfold sqrtGenerator
      ring
    rw [← h]
    exact B.div_mem (B.sub_mem hg B.one_mem)
      (by simpa only [one_add_one_eq_two] using B.add_mem B.one_mem B.one_mem)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    have ht : zeta 5 + (zeta 5)⁻¹ ∈ real 5 :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    exact (real 5).add_mem ((real 5).mul_mem
      (show (2 : Qbar) ∈ real 5 from by
        simpa only [one_add_one_eq_two] using (real 5).add_mem (real 5).one_mem (real 5).one_mem) ht) (real 5).one_mem

variable {I : Type*} {F : I → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

theorem algebraic_traces_in_real_field (m : ℕ)
    (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (ho : ∀ i, orderOf (A i) = 5) (ht : ∀ i, t i ≠ 0)
    (a : I → Qbar) (ha : ∀ i, a i = (↑(actualEulerT ((A i)^m) (t i) : full 5) : Qbar)) :
    IntermediateField.adjoin ℚ (Set.range a) ≤ real 5 := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [ha i]
  have hpow : A i ^ 5 = 1 := by simpa only [ho i] using pow_orderOf_eq_one (A i)
  refine EulerTraceRealField.euler_trace_mem_real 5 ((A i)^m) ?_ (t i) (ht i)
  rw [← pow_mul, Nat.mul_comm, pow_mul,hpow,one_pow]

theorem residue_card_of_trace_containment (E : IntermediateField ℚ Qbar)
    (he : E ≤ real 5) (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver primeThree] :
    Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9 := by
  let i := IntermediateField.inclusion he
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_injective i.toLinearMap i.injective
  letI : NumberField E := ⟨⟩
  have hd : Module.finrank ℚ E ≤ Module.finrank ℚ (real 5) :=
    LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective
  rw [level_five_real_degree] at hd
  exact actual_residue_card_three_or_nine hd P

theorem level_five_residue_realization {E : Type*} [Field E] [NumberField E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver primeThree]
    {L : Type*} [Field L] [Fintype L] [Algebra ((𝓞 E) ⧸ P) L]
    [FiniteDimensional ((𝓞 E) ⧸ P) L] [IsGalois ((𝓞 E) ⧸ P) L]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) L)
    (hr : Continuous r) (ha : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (S : Set (Qbar ≃ₐ[real 5] Qbar)) (hd : Dense (DenseFrobeniusPromotion.conjugates S))
    (hu : ∀ g ∈ S, ∃ x : 𝓞 E,
      algebraMap ((𝓞 E) ⧸ P) L (Ideal.Quotient.mk P x) = (r g).trace) :
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L))
      (s : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) ((𝓞 E) ⧸ P)),
      ∀ g, (s g).map (algebraMap ((𝓞 E) ⧸ P) L) =
        LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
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
  apply level_five_residual_model r hr h2 ha S hd
  intro g hg
  obtain ⟨x,hx⟩ := hu g hg
  exact ⟨Ideal.Quotient.mk P x,hx⟩

end
end PaperIII.LevelFiveCoefficientRealization
