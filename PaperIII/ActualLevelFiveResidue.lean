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
  have hdeg := Ideal.inertiaDeg_le_finrank (S := 𝓞 E) (K := ℚ) (L := E) P primeThree_ne_bot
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
  ⟨⟩

/-- Any actual intermediate coefficient field of the real level-five
field has residue cardinality 3 or 9 at an actual prime above 3. -/
theorem subfield_residue_card (E : IntermediateField ℚ (real 5))
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver primeThree] :
    Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9 := by
  letI := real_five_number_field
  letI : NumberField E := NumberField.of_intermediateField E
  have he : Module.finrank ℚ E ≤ Module.finrank ℚ (real 5) :=
    LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective
  rw [LevelFiveDescent.level_five_real_degree] at he
  exact actual_residue_card_three_or_nine he P

/-- The square-root element of the actual chosen real cyclotomic field. -/
def sqrtFive : real 5 :=
  2 * (⟨zeta 5 + (zeta 5)⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : real 5) + 1

theorem sqrtFive_sq : sqrtFive^2 = 5 := by
  apply (real 5).val.injective
  norm_num [sqrtFive] 
  exact LevelFiveDescent.level_five_trace_sqrt

def sqrtFiveInteger : 𝓞 (real 5) :=
  ⟨sqrtFive, ⟨Polynomial.X^2 - Polynomial.C (5:ℤ),
    Polynomial.monic_X_pow_sub_C _ (by decide), by simp [sqrtFive_sq]⟩⟩

theorem sqrtFiveInteger_sq : sqrtFiveInteger^2 = 5 := by
  apply NumberField.RingOfIntegers.coe_injective (K := real 5)
  rw [map_pow, map_ofNat]
  exact sqrtFive_sq

/-- Every actual prime of K_5 above 3 has residue cardinality 9.
The finite-field contradiction uses the actual reduction of sqrt(5). -/
theorem real_five_residue_nine (P : Ideal (𝓞 (real 5)))
    [P.IsPrime] [P.LiesOver primeThree] :
    Nat.card ((𝓞 (real 5)) ⧸ P) = 9 := by
  letI := real_five_number_field
  have hp : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot primeThree_ne_bot P
  letI : P.IsMaximal := ‹P.IsPrime›.isMaximal hp
  letI : Field ((𝓞 (real 5)) ⧸ P) := Ideal.Quotient.field P
  letI : Finite ((𝓞 (real 5)) ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hp
  letI : Fintype ((𝓞 (real 5)) ⧸ P) := Fintype.ofFinite _
  have hcases := actual_residue_card_three_or_nine
    (E := real 5) (by rw [LevelFiveDescent.level_five_real_degree]) P
  rcases hcases with h3 | h9
  · exfalso
    let k := (𝓞 (real 5)) ⧸ P
    let z : k := Ideal.Quotient.mk P sqrtFiveInteger
    have hz3 : (3:k) = 0 := by
      change Ideal.Quotient.mk P (algebraMap ℤ (𝓞 (real 5)) (3:ℤ)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((P.mem_of_liesOver primeThree (3:ℤ)).mp (Ideal.mem_span_singleton_self _))
    have hz2 : z^2 = (5:k) := by
      change (Ideal.Quotient.mk P sqrtFiveInteger)^2 = (5:k)
      rw [← map_pow,sqrtFiveInteger_sq]
      exact map_ofNat (Ideal.Quotient.mk P) 5
    have hcard : Fintype.card k = 3 := by rw [← Nat.card_eq_fintype_card]; exact h3
    have hpow := FiniteField.pow_card z
    rw [hcard] at hpow
    have hneg : z^2 = -1 := by linear_combination hz2 + 2*hz3
    have hzero : z = 0 := by
      have hh : (2:k)*z = 0 := by linear_combination z*hneg-hpow
      have h2 : (2:k) ≠ 0 := by
        intro h
        have hone : (1:k) = 0 := by linear_combination hz3-h
        exact one_ne_zero hone
      exact (mul_eq_zero.mp hh).resolve_left h2
    rw [hzero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  · exact h9

end
end PaperIII.ActualLevelFiveResidue
