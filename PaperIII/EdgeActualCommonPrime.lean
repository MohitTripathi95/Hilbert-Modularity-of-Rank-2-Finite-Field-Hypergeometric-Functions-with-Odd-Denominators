import PaperIII.EdgeCoefficientTower

/-! Choose the prime on the actual compositum, rather than an arbitrary
ambient coefficient field; its contractions to the two supplied
coefficient fields are maximal. The effective motive identification and
Hecke reciprocity are still required. -/
namespace PaperIII.EdgeActualCommonPrime
open NumberField EdgeCoefficientTower Manuscript37CommonPrime
noncomputable section
variable {C : Type*} [Field C] [NumberField C]

theorem actual_compositum_prime (E H : IntermediateField ℚ C)
    (p : Ideal ℤ) [p.IsMaximal] (ell : ℕ) (hp : (ell : ℤ) ∈ p) :
    ∃ P : Ideal (𝓞 (commonField E H)), P.IsMaximal ∧ P.LiesOver p ∧
      (ell : 𝓞 (commonField E H)) ∈ P := by
  obtain ⟨P,hmax,hover⟩ := common_prime_exists (C := commonField E H) p
  letI := hover
  refine ⟨P,hmax,hover,?_⟩
  have h := (Ideal.mem_of_liesOver P p (ell : ℤ)).mp hp
  simpa only [map_natCast,Int.cast_natCast] using h

theorem simultaneous_contractions (E H : IntermediateField ℚ C)
    (P : Ideal (𝓞 (commonField E H))) [P.IsMaximal] :
    letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
    letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
    (restrictedPrime (E := E) P).IsMaximal ∧
      (restrictedPrime (E := H) P).IsMaximal := by
  letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
  letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
  exact ⟨restricted_prime_maximal P, restricted_prime_maximal P⟩

end
end PaperIII.EdgeActualCommonPrime
