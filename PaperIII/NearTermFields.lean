import Mathlib
/-! Lemmas 34 and 35. All cyclotomic fields are constructed as actual
subfields of a common ambient field. The trace-field inclusion is
proved by the integral Chebyshev recurrence, as in the supplied
AxiomProver NumberTheory/Cyclotomic.lean. -/
namespace PaperIII.NearTermFields
open IntermediateField
noncomputable section
variable {L : Type*} [Field L] [Algebra ℚ L]
def fullField (z : L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ {z}
def realField (z : L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ {z+z⁻¹}

theorem real_le_full (z : L) : realField z ≤ fullField z := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x rfl
  have hz : z ∈ fullField z := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact (fullField z).add_mem hz ((fullField z).inv_mem hz)

theorem trace_power_mem (z : L) (hz : z ≠ 0) (n : ℕ) :
    z^n+z⁻¹^n ∈ realField z := by
  have ht : z+z⁻¹ ∈ realField z := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have h : ∀ n : ℕ, z^n+z⁻¹^n ∈ realField z ∧ z^(n+1)+z⁻¹^(n+1) ∈ realField z := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, zero_add, pow_one] using
        And.intro ((realField z).add_mem (realField z).one_mem (realField z).one_mem) ht
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have he : z^(n+1+1)+z⁻¹^(n+1+1) =
        (z+z⁻¹)*(z^(n+1)+z⁻¹^(n+1))-(z^n+z⁻¹^n) := by
        simp only [pow_succ]
        field_simp
        <;> ring
      rw [he]
      exact (realField z).sub_mem ((realField z).mul_mem ht ih.2) ih.1
  exact (h n).1

theorem real_power_inclusion (z : L) (hz : z ≠ 0) (n : ℕ) :
    realField (z^n) ≤ realField z := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x rfl
  rw [← inv_pow]
  exact trace_power_mem z hz n

theorem real_field_of_divisor {M N : ℕ} [NeZero N] {z w : L}
    (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w M) (hd : M ∣ N) :
    realField w ≤ realField z := by
  have h : w^N = 1 := by
    obtain ⟨a,rfl⟩ := hd
    rw [pow_mul,hw.pow_eq_one,one_pow]
  obtain ⟨n,_,hn⟩ := hz.eq_pow_of_pow_eq_one h
  rw [← hn]
  exact real_power_inclusion z (hz.ne_zero (NeZero.ne N)) n

theorem relative_abelian {K E : Type*} [Field K] [Field E] [Algebra K E]
    (A B : IntermediateField K E) (h : A ≤ B) [IsAbelianGalois K E] :
    letI : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsAbelianGalois A B := by
  letI : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq'
    (IntermediateField.inclusion h).comp_algebraMap.symm
  letI : IsAbelianGalois K B := inferInstance
  exact IsAbelianGalois.tower_top K A B

theorem primitive_not_fixed_by_inversion {N : ℕ} (hN : 2 < N) {z : L}
    (hz : IsPrimitiveRoot z N) : z ≠ z⁻¹ := by
  intro he
  have hn : z ≠ 0 := hz.ne_zero (by omega)
  have hp : z^2 = 1 := by
    calc
      z^2 = z*z := pow_two z
      _ = z⁻¹*z := congrArg (· * z) he
      _ = 1 := inv_mul_cancel₀ hn
  have hd := Nat.le_of_dvd (by decide : 0 < 2) (hz.dvd_of_pow_eq_one 2 hp)
  omega
end
end PaperIII.NearTermFields
