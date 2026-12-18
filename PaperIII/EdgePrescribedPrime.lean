import PaperIII.EdgeActualCommonPrime

/-! Extend a prescribed source coefficient prime to the actual
compositum, retaining its contraction and the common residual
characteristic. This avoids choosing a new unrelated source prime.
Hecke reciprocity and motivic representation identification remain
separate. -/
namespace PaperIII.EdgePrescribedPrime
open NumberField EdgeCoefficientTower Manuscript37CommonPrime
noncomputable section
variable {C : Type*} [Field C] [NumberField C]

theorem prescribed_source_prime (E H : IntermediateField ℚ C)
    (p : Ideal (𝓞 E)) [p.IsMaximal] :
    letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
    letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
    ∃ P : Ideal (𝓞 (commonField E H)), P.IsMaximal ∧
      restrictedPrime (E := E) P = p ∧ (restrictedPrime (E := H) P).IsMaximal := by
  letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
  letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
  obtain ⟨P,hP,hover⟩ := common_prime_over_source (C := commonField E H) E p
  letI := hP
  letI := hover
  refine ⟨P,hP,?_,restricted_prime_maximal P⟩
  exact (Ideal.LiesOver.over (P := P) (p := p)).symm

theorem prescribed_source_prime_characteristic (E H : IntermediateField ℚ C)
    (p : Ideal (𝓞 E)) [p.IsMaximal] (ell : ℕ) (hp : (ell : 𝓞 E) ∈ p) :
    letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
    letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
    ∃ P : Ideal (𝓞 (commonField E H)), P.IsMaximal ∧
      restrictedPrime (E := E) P = p ∧ (restrictedPrime (E := H) P).IsMaximal ∧
      (ell : 𝓞 (commonField E H)) ∈ P ∧
      (ell : 𝓞 H) ∈ restrictedPrime (E := H) P := by
  letI : Algebra E (commonField E H) := (sourceEmbedding E H).toAlgebra
  letI : Algebra H (commonField E H) := (targetEmbedding E H).toAlgebra
  obtain ⟨P,hP,hsource,htarget⟩ := prescribed_source_prime E H p
  have h : (ell : 𝓞 E) ∈ restrictedPrime (E := E) P := hsource.symm ▸ hp
  change algebraMap (𝓞 E) (𝓞 (commonField E H)) (ell : 𝓞 E) ∈ P at h
  have hell : (ell : 𝓞 (commonField E H)) ∈ P := by simpa only [map_natCast] using h
  exact ⟨P,hP,hsource,htarget,hell,common_prime_residue_characteristic P ell hell⟩

end
end PaperIII.EdgePrescribedPrime
