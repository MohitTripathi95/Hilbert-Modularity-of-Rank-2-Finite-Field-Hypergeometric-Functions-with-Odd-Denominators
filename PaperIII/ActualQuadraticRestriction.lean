import PaperIII.ManuscriptFields
import PaperIII.AbsoluteGaloisQuotients
import Mathlib.FieldTheory.Galois.Basic

/-! Identify the actual quadratic restriction in one common algebraic
closure. Reuse the previously verified degree-two cyclotomic calculation
and Mathlib's canonical fixing-subgroup equivalence. This does not prove
the residual geometric comparison or the automorphic character lift. -/
namespace PaperIII.ActualQuadraticRestriction
open IntermediateField ManuscriptFields
noncomputable section

variable (N : ℕ) [NeZero N]

/-- View the full cyclotomic field as an intermediate field over its
real subfield, inside the same algebraic closure of the rationals. -/
abbrev quadraticField : IntermediateField (real N) Qbar :=
  IntermediateField.extendScalars (real_le_full N)

theorem quadraticField_degree (hN : 2 < N) :
    Module.finrank (real N) (quadraticField N) = 2 := by
  letI : Algebra (real N) (full N) := realAlgebra N
  change Module.finrank (real N) (full N) = 2
  exact quadratic_degree N hN

instance quadraticField_finite : FiniteDimensional (real N) (quadraticField N) := by
  let i := IntermediateField.inclusion (real_le_full N)
  letI : Algebra (real N) (full N) := realAlgebra N
  letI : IsScalarTower ℚ (real N) (full N) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  change FiniteDimensional (real N) (full N)
  exact FiniteDimensional.right ℚ (real N) (full N)

instance quadraticField_galois : IsGalois (real N) (quadraticField N) := by
  let i := IntermediateField.inclusion (real_le_full N)
  letI : Algebra (real N) (full N) := realAlgebra N
  letI : IsScalarTower ℚ (real N) (full N) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  letI : IsAbelianGalois ℚ (full N) := cyclotomic_abelian N
  change IsGalois (real N) (full N)
  exact IsGalois.tower_top_of_isGalois ℚ (real N) (full N)

def quadraticQuotient :
    (Qbar ≃ₐ[real N] Qbar) →*
      (quadraticField N ≃ₐ[real N] quadraticField N) :=
  AlgEquiv.restrictNormalHom (quadraticField N)

theorem quadraticQuotient_surjective : Function.Surjective (quadraticQuotient N) := by
  letI : IsGalois ℚ Qbar := inferInstance
  letI : IsGalois (real N) Qbar :=
    IsGalois.tower_top_of_isGalois ℚ (real N) Qbar
  exact AlgEquiv.restrictNormalHom_surjective Qbar

theorem quadraticQuotient_card (hN : 2 < N) :
    Nat.card (quadraticField N ≃ₐ[real N] quadraticField N) = 2 := by
  rw [IsGalois.card_aut_eq_finrank]
  exact quadraticField_degree N hN

theorem quadraticQuotient_kernel :
    (quadraticQuotient N).ker = (quadraticField N).fixingSubgroup :=
  IntermediateField.restrictNormalHom_ker (quadraticField N)

def quadraticKernelEquiv :
    (quadraticQuotient N).ker ≃* (Qbar ≃ₐ[quadraticField N] Qbar) := by
  rw [quadraticQuotient_kernel]
  exact IntermediateField.fixingSubgroupEquiv (quadraticField N)

end
end PaperIII.ActualQuadraticRestriction
