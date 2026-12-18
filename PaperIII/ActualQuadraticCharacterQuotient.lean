import PaperIII.FiniteAlgebraicCharacter

/-! A quadratic continuous algebraic character of the actual absolute
Galois group descends to a quadratic character on a finite Galois
quotient. This supplies finite arithmetic descent data, but does not
assert global class field or Hilbert Hecke reciprocity. -/
namespace PaperIII.ActualQuadraticCharacterQuotient
open AbsoluteGaloisQuotients FiniteAlgebraicCharacter
noncomputable section
variable (K E : Type*) [Field K] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]

theorem quadratic_character_factors
    (ν : AbsGal K →* Eˣ) (hν : Continuous ν)
    (hsign : ∀ g : AbsGal K, ν g * ν g = 1) :
    ∃ j : FiniteNormal K,
      ∃ νj : (extension K j ≃ₐ[K] extension K j) →* Eˣ,
        ν = νj.comp (restriction K j) ∧
        ∀ a, νj a * νj a = 1 := by
  obtain ⟨j,νj,hfactor⟩ := finite_character_factors K E ν hν
  refine ⟨j,νj,hfactor,?_⟩
  intro a
  obtain ⟨g,hg⟩ := restriction_surjective K j a
  have he : ν g = νj (restriction K j g) :=
    DFunLike.congr_fun hfactor g
  rw [hg] at he
  rw [← he]
  exact hsign g

theorem quadratic_finite_lift_independent
    (ν : AbsGal K →* Eˣ) (hν : Continuous ν)
    (hsign : ∀ g : AbsGal K, ν g * ν g = 1) :
    ∃ j : FiniteNormal K, ∀ g h : AbsGal K,
      restriction K j g = restriction K j h → ν g = ν h := by
  obtain ⟨j,νj,hfactor,hquadratic⟩ := quadratic_character_factors K E ν hν hsign
  refine ⟨j,?_⟩
  intro g h hg
  rw [hfactor]
  change νj (restriction K j g) = νj (restriction K j h)
  rw [hg]

end
end PaperIII.ActualQuadraticCharacterQuotient
