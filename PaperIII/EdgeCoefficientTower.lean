import PaperIII.Manuscript37CommonPrime
import Mathlib.RingTheory.Ideal.GoingUp

/-! Common field and actual prime existence in a number field.
The Hecke-character lift still requires the reciprocity correspondence. -/
namespace PaperIII.EdgeCoefficientTower
open NumberField Manuscript37CommonPrime
noncomputable section
variable {C : Type*} [Field C] [NumberField C]

def commonField (E H : IntermediateField ℚ C) : IntermediateField ℚ C := E ⊔ H

def sourceEmbedding (E H : IntermediateField ℚ C) : E →ₐ[ℚ] commonField E H :=
  IntermediateField.inclusion le_sup_left

def targetEmbedding (E H : IntermediateField ℚ C) : H →ₐ[ℚ] commonField E H :=
  IntermediateField.inclusion le_sup_right

theorem common_field_finite (E H : IntermediateField ℚ C) :
    FiniteDimensional ℚ (commonField E H) := inferInstance

theorem common_prime_exists (p : Ideal ℤ) [p.IsMaximal] :
    ∃ P : Ideal (𝓞 C), P.IsMaximal ∧ P.LiesOver p :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral p

theorem common_prime_over_source (E : Type*) [Field E] [NumberField E]
    [Algebra E C] (p : Ideal (𝓞 E)) [p.IsMaximal] :
    ∃ P : Ideal (𝓞 C), P.IsMaximal ∧ P.LiesOver p :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral p

end
end PaperIII.EdgeCoefficientTower
