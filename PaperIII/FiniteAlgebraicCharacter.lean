import PaperIII.AbsoluteGaloisQuotients
/-! Factor the actual continuous algebraic character with discrete
value group through an actual finite normal extension. This removes
the supplied-quotient hypothesis of the verified promotion theorem.
It does not formalize the independent Hilbert eigenform attachment. -/
namespace PaperIII.FiniteAlgebraicCharacter
open AbsoluteGaloisQuotients
noncomputable section
variable (K E : Type*) [Field K] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]

theorem finite_character_factors
    (ν : AbsGal K →* Eˣ) (hν : Continuous ν) :
    ∃ j : FiniteNormal K,
      ∃ νj : (extension K j ≃ₐ[K] extension K j) →* Eˣ,
        ν = νj.comp (restriction K j) := by
  let U : Set (AbsGal K) := ν ⁻¹' ({1} : Set Eˣ)
  have hU : IsOpen U := (isOpen_discrete ({1} : Set Eˣ)).preimage hν
  have hone : (1 : AbsGal K) ∈ U := by simp [U]
  obtain ⟨j,hj⟩ := restriction_neighborhood_basis K 1 U hU hone
  have hfib (a b : AbsGal K) (h : restriction K j a = restriction K j b) : ν a = ν b := by
    have hk : restriction K j (a⁻¹*b) = restriction K j 1 := by
      rw [map_mul,map_inv,h,inv_mul_cancel,map_one]
    have hm : ν (a⁻¹*b) = 1 := hj _ hk
    rw [map_mul,map_inv] at hm
    exact inv_mul_eq_one.mp hm
  let lift : (extension K j ≃ₐ[K] extension K j) → AbsGal K :=
    fun a => Classical.choose (restriction_surjective K j a)
  have hl (a) : restriction K j (lift a) = a :=
    Classical.choose_spec (restriction_surjective K j a)
  let χ : (extension K j ≃ₐ[K] extension K j) →* Eˣ :=
    { toFun := fun a => ν (lift a)
      map_one' := by
        calc ν (lift 1) = ν 1 := hfib _ _ (by rw [hl,map_one])
             _ = 1 := map_one ν
      map_mul' := by
        intro a b
        calc ν (lift (a*b)) = ν (lift a*lift b) := hfib _ _ (by rw [hl,map_mul,hl,hl])
             _ = ν (lift a)*ν (lift b) := map_mul ν _ _ }
  refine ⟨j,χ,?_⟩
  apply MonoidHom.ext
  intro g
  change ν g = ν (lift (restriction K j g))
  exact hfib _ _ (by rw [hl])
end
end PaperIII.FiniteAlgebraicCharacter
