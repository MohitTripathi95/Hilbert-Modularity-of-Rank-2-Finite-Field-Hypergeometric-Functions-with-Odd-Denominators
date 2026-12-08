import PaperIII.Manuscript79PrimeReduction
import PaperIII.EdgeBookkeeping

/-! The common prime is an actual maximal ideal in the common
number-field integer ring, with induced reductions on both subfields.
The independent choice of primes is deliberately not made. -/
namespace PaperIII.Manuscript37CommonPrime
open NumberField
noncomputable section
attribute [local instance] Ideal.Quotient.field

variable {E C : Type*} [Field E] [NumberField E]
  [Field C] [NumberField C] [Algebra E C]

def restrictedPrime (P : Ideal (𝓞 C)) : Ideal (𝓞 E) :=
  P.comap (algebraMap (𝓞 E) (𝓞 C))

theorem restricted_prime_maximal (P : Ideal (𝓞 C)) [P.IsMaximal] :
    (restrictedPrime (E := E) P).IsMaximal :=
  Ideal.isMaximal_under_of_isIntegral_of_isMaximal P

def commonResidueEmbedding (P : Ideal (𝓞 C)) :
    (𝓞 E ⧸ restrictedPrime (E := E) P) →+* (𝓞 C ⧸ P) :=
  Ideal.quotientMap P (algebraMap (𝓞 E) (𝓞 C)) le_rfl

theorem common_residue_embedding_injective (P : Ideal (𝓞 C)) [P.IsMaximal] :
    Function.Injective (commonResidueEmbedding (E := E) P) := by
  letI := restricted_prime_maximal (E := E) P
  exact (commonResidueEmbedding (E := E) P).injective

theorem common_residue_square (P : Ideal (𝓞 C)) :
    (commonResidueEmbedding (E := E) P).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk P).comp (algebraMap (𝓞 E) (𝓞 C)) := by
  ext x
  rfl

theorem common_prime_residue_characteristic (P : Ideal (𝓞 C))
    (ell : ℕ) (hP : (ell : 𝓞 C) ∈ P) :
    (ell : 𝓞 E) ∈ restrictedPrime (E := E) P := by
  change algebraMap (𝓞 E) (𝓞 C) (ell : 𝓞 E) ∈ P
  simpa only [map_natCast] using hP

end
end PaperIII.Manuscript37CommonPrime
