import PaperIII.EulerTraceRealField
import PaperIII.ActualLevelFiveResidue

/-! The actual trace-generated number field of explicit Euler values
in the common algebraic closure. A supplied motivic Frobenius
identification can transfer the containment, but is not proved by
this algebraic result. -/
namespace PaperIII.LevelFiveTraceGeneratedField
open ManuscriptFields NumberField
noncomputable section
variable {I : Type*} {F : I → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

def traceField (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i) :
    IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ (Set.range fun i => (↑(actualEulerT (A i) (t i) : full 5) : Qbar))

theorem traceField_le_real (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (hA : ∀ i, A i ^ 5 = 1) (ht : ∀ i, t i ≠ 0) :
    traceField A t ≤ real 5 := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x ⟨i,rfl⟩
  exact EulerTraceRealField.euler_trace_mem_real 5 (A i) (hA i) (t i) (ht i)

theorem traceField_finite (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (hA : ∀ i, A i ^ 5 = 1) (ht : ∀ i, t i ≠ 0) :
    FiniteDimensional ℚ (traceField A t) :=
  FiniteDimensional.of_injective
    (IntermediateField.inclusion (traceField_le_real A t hA ht)).toLinearMap
    (IntermediateField.inclusion (traceField_le_real A t hA ht)).injective

theorem traceField_degree_bound (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (hA : ∀ i, A i ^ 5 = 1) (ht : ∀ i, t i ≠ 0) :
    Module.finrank ℚ (traceField A t) ≤ 2 := by
  letI := traceField_finite A t hA ht
  rw [← LevelFiveDescent.level_five_real_degree]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.inclusion (traceField_le_real A t hA ht)).toLinearMap)
    (IntermediateField.inclusion (traceField_le_real A t hA ht)).injective

theorem traceField_residue_card (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (hA : ∀ i, A i ^ 5 = 1) (ht : ∀ i, t i ≠ 0)
    (P : Ideal (𝓞 (traceField A t))) [P.IsPrime]
    [P.LiesOver ActualLevelFiveResidue.primeThree] :
    Nat.card ((𝓞 (traceField A t)) ⧸ P) = 3 ∨ Nat.card ((𝓞 (traceField A t)) ⧸ P) = 9 := by
  letI := traceField_finite A t hA ht
  letI : NumberField (traceField A t) := ⟨⟩
  exact ActualLevelFiveResidue.actual_residue_card_three_or_nine (traceField_degree_bound A t hA ht) P

end
end PaperIII.LevelFiveTraceGeneratedField
