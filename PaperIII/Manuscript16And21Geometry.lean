import PaperIII.Manuscript16Parameters
import PaperIII.ArchivePrimitiveProjectors

/-! Exact Jacobi exponent and the four distinct branch sections for
the unshifted GPRV datum. The relative smooth proper model and its
lisse cohomology are not assumed to follow from these identities alone. -/
namespace PaperIII.Manuscript16And21Geometry
open Manuscript16Parameters
noncomputable section

def jacobiDelta (a c : ℚ) : ℕ := by
  classical
  exact if (∀ z : ℤ, a ≠ z) ∧ (∀ z : ℤ, c ≠ z) then 1 else 0

theorem actual_jacobi_delta (N m : ℕ) :
    jacobiDelta (upperA N m) lowerC = 0 := by
  classical
  unfold jacobiDelta
  apply if_neg
  intro h
  exact h.2 1 (by norm_num [lowerC])

/-- Literal Gauss-sum quotient of the Jacobi correction for the
unshifted symmetric datum; both lower characters are trivial. -/
theorem jacobi_correction_gauss
    {F K : Type*} [Field F] [Fintype F] [Field K]
    (A : MulChar F K) (psi : AddChar F K)
    (hq : (Fintype.card F : K) ≠ 0) (hp : psi.IsPrimitive)
    (hpsi : psi ≠ 1) (ha : A ≠ 1) :
    (gaussSum A⁻¹ psi * gaussSum A psi * gaussSum (1 : MulChar F K) psi *
      gaussSum (1 : MulChar F K) psi) /
      (gaussSum A psi * gaussSum A⁻¹ psi) = 1 := by
  have hai : A⁻¹ ≠ 1 := by simpa using ha
  have hA := gaussSum_ne_zero_of_nontrivial hq ha hp
  have hAi := gaussSum_ne_zero_of_nontrivial hq hai hp
  rw [gaussSum_one_left hpsi]
  field_simp
  <;> ring

/-- Distinct branch points in the affine coordinate plus the point
at infinity. The actual relative normalization remains a separate goal. -/
theorem branch_sections_distinct {K : Type*} [Field K] (t : K)
    (ht : t ≠ 0) (h1 : t ≠ 1) :
    (0 : K) ≠ 1 ∧ t⁻¹ ≠ 0 ∧ t⁻¹ ≠ 1 := by
  refine ⟨zero_ne_one,inv_ne_zero ht,?_⟩
  intro h
  apply h1
  have h' := congrArg (fun x : K => x⁻¹) h
  simpa using h'

theorem all_branch_exponents_prime_to_N (N m : ℕ) (hm : m.Coprime N)
    (hmN : m ≤ N) : (N-m).Coprime N := by
  have he : m + (N-m) = N := Nat.add_sub_of_le hmN
  have h := hm
  rw [← he] at h ⊢
  simpa [Nat.coprime_add_self_right,Nat.add_comm] using h.symm

end
end PaperIII.Manuscript16And21Geometry
