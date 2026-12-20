import PaperIII.ExternalChebotarevBridge
import PaperIII.ActualQuadraticCharacterQuotient

/-! Prime values of a continuous quadratic character through actual
finite normal quotients and the chosen arithmetic Frobenius. This
proves independence of the representative of the unramified class.
Global reciprocity with a Hecke character is still a separate theorem. -/
namespace PaperIII.ExternalQuadraticPrimeValues
open NumberField AbsoluteGaloisQuotients ExternalChebotarevBridge Chebotarev
noncomputable section
variable {K E : Type*} [Field K] [NumberField K] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
set_option maxHeartbeats 5000000

theorem finite_character_prime_value
    (j : FiniteNormal K) (ν : AbsGal K →* Eˣ)
    (νj : (extension K j ≃ₐ[K] extension K j) →* Eˣ)
    (hν : ν = νj.comp (restriction K j))
    (p : Ideal (𝓞 K)) (hp : p.IsPrime)
    (hu : UnramifiedIn K (extension K j) p)
    (σ : extension K j ≃ₐ[K] extension K j)
    (hσ : frobeniusClass K (extension K j) p = ConjClasses.mk σ) :
    ν (chosenArithmeticFrobenius p) = νj σ := by
  rw [hν]
  change νj (restriction K j (chosenArithmeticFrobenius p)) = νj σ
  have hc := chosen_arithmetic_frobenius_spec p hp j hu
  obtain ⟨z,hz⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hσ.symm.trans hc))
  rw [← hz,map_mul,map_mul,map_inv,mul_comm (νj z) (νj σ),mul_assoc,mul_inv_cancel,mul_one]

theorem quadratic_prime_sign (ν : AbsGal K →* Eˣ)
    (hq : ∀ g, ν g * ν g = 1) (p : Ideal (𝓞 K)) :
    (ν (chosenArithmeticFrobenius p) : E) = 1 ∨
      (ν (chosenArithmeticFrobenius p) : E) = -1 := by
  let a : E := ν (chosenArithmeticFrobenius p)
  have h : a*a = 1 := congrArg Units.val (hq (chosenArithmeticFrobenius p))
  have hzero : (a-1)*(a+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hzero with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · right
    change a = -1
    linear_combination h₂

theorem quadratic_character_prime_realization
    (ν : AbsGal K →* Eˣ) (hν : Continuous ν) (hq : ∀ g, ν g * ν g = 1) :
    ∃ j : FiniteNormal K,
      ∃ νj : (extension K j ≃ₐ[K] extension K j) →* Eˣ,
        ν = νj.comp (restriction K j) ∧
        (∀ a, νj a * νj a = 1) ∧
        ∀ p : Ideal (𝓞 K), p.IsPrime → UnramifiedIn K (extension K j) p →
          ∀ σ, frobeniusClass K (extension K j) p = ConjClasses.mk σ →
            ν (chosenArithmeticFrobenius p) = νj σ := by
  obtain ⟨j,νj,hfactor,hsq⟩ :=
    ActualQuadraticCharacterQuotient.quadratic_character_factors K E ν hν hq
  exact ⟨j,νj,hfactor,hsq,fun p hp hu σ hσ =>
    finite_character_prime_value j ν νj hfactor p hp hu σ hσ⟩

end
end PaperIII.ExternalQuadraticPrimeValues
