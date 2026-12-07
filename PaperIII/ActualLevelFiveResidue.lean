import PaperIII.LevelFiveDescent
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
/-! Actual ring-of-integers residue degree above 3. This does not
assume the residue degree bound as an extra mathematical input. -/
namespace PaperIII.ActualLevelFiveResidue
open NumberField ManuscriptFields
noncomputable section

def primeThree : Ideal ℤ := Ideal.span ({(3:ℤ)} : Set ℤ)

theorem primeThree_ne_bot : primeThree ≠ ⊥ := by
  simp [primeThree]

instance primeThree_prime : primeThree.IsPrime :=
  (Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))

instance primeThree_maximal : primeThree.IsMaximal :=
  primeThree_prime.isMaximal primeThree_ne_bot

theorem primeThree_norm : Ideal.absNorm primeThree = 3 := by
  rw [primeThree,Ideal.absNorm_span_singleton]
  simp

theorem actual_residue_card_three_or_nine {E : Type*} [Field E] [NumberField E]
    (hE : Module.finrank ℚ E ≤ 2) (P : Ideal (𝓞 E))
    [P.IsPrime] [P.LiesOver primeThree] :
    Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9 := by
  have hp : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot primeThree_ne_bot P
  letI : P.IsMaximal := ‹P.IsPrime›.isMaximal hp
  have hdeg := Ideal.inertiaDeg_le_finrank ℚ E P primeThree_ne_bot
  rw [Ideal.inertiaDeg'_eq_inertiaDeg] at hdeg
  have hpos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
  have hle : P.inertiaDeg ℤ ≤ 2 := hdeg.trans hE
  have hcases : P.inertiaDeg ℤ = 1 ∨ P.inertiaDeg ℤ = 2 := by omega
  have hnorm := Ideal.absNorm_pow_inertiaDeg primeThree P
  rw [primeThree_norm] at hnorm
  change Ideal.absNorm P = 3 ∨ Ideal.absNorm P = 9
  rw [← hnorm]
  rcases hcases with h | h <;> simp [h]

theorem real_five_number_field : NumberField (real 5) :=
  ⟨inferInstance,inferInstance⟩

/-- Any actual intermediate coefficient field of the real level-five
field has residue cardinality 3 or 9 at an actual prime above 3. -/
theorem subfield_residue_card (E : IntermediateField ℚ (real 5))
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver primeThree] :
    Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9 := by
  letI := real_five_number_field
  letI : NumberField E := NumberField.of_intermediateField E
  have he : Module.finrank ℚ E ≤ Module.finrank ℚ (real 5) :=
    LinearMap.finrank_le_finrank_of_injective E.val.toLinearMap E.val.injective
  rw [LevelFiveDescent.level_five_real_degree] at he
  exact actual_residue_card_three_or_nine he P

end
end PaperIII.ActualLevelFiveResidue
