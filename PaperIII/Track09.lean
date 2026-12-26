import PaperIII.LevelFiveCoefficientRealization

-- Terminal cases and thin sets | 1.3, 7.4, 7.5, 7.6, 7.7, 7.11, 7.12, 7.13
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Terminal
open NumberField ManuscriptFields ActualLevelFiveResidue LevelFiveCoefficientRealization
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

-- Lemma 7.5, the actual change of variables on affine points.
def bcmCurveEquiv {K : Type*} [Field K] (μ : K) (hμ : μ ≠ 0) :
    {p : K × K // p.2^2 + p.1*p.2 + p.2 = μ*p.1^3} ≃
    {p : K × K // p.2^2 + p.1*p.2 + μ*p.2 = p.1^3} where
  toFun p := ⟨(μ*p.val.1, μ*p.val.2),by
    dsimp only
    linear_combination μ^2 * p.property⟩
  invFun p := ⟨(p.val.1/μ,p.val.2/μ),by
    dsimp only
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ)
    calc
      _ = p.val.2^2 + p.val.1*p.val.2 + μ*p.val.2 := by field_simp <;> ring
      _ = p.val.1^3 := p.property
      _ = _ := by field_simp <;> ring⟩
  left_inv p := by
    apply Subtype.ext
    simp [hμ]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change μ * (p.val.1 / μ) = p.val.1
      rw [mul_comm μ, div_mul_cancel₀ _ hμ]
    · change μ * (p.val.2 / μ) = p.val.2
      rw [mul_comm μ, div_mul_cancel₀ _ hμ]

theorem bcm_affine_card {K : Type*} [Field K] (μ : K) (hμ : μ ≠ 0) :
    Nat.card {p : K × K // p.2^2 + p.1*p.2 + p.2 = μ*p.1^3} =
    Nat.card {p : K × K // p.2^2 + p.1*p.2 + μ*p.2 = p.1^3} :=
  Nat.card_congr (bcmCurveEquiv μ hμ)

-- The equality with the generated trace field and dense good-place
-- formulas must come from the geometric system. No descent is postulated.
theorem five_field_and_residue {I : Type*} {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] (m : ℕ)
    (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (ho : ∀ i, orderOf (A i) = 5) (ht : ∀ i, t i ≠ 0)
    (a : I → Qbar) (ha : ∀ i, a i = (↑(actualEulerT ((A i)^m) (t i) : full 5) : Qbar))
    (E : IntermediateField ℚ Qbar) [NumberField E]
    (gen : E = IntermediateField.adjoin ℚ (Set.range a))
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver primeThree]
    {L : Type*} [Field L] [Fintype L] [Algebra ((𝓞 E) ⧸ P) L]
    [FiniteDimensional ((𝓞 E) ⧸ P) L] [IsGalois ((𝓞 E) ⧸ P) L]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) L)
    (hr : Continuous r) (hirr : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (S : Set (Qbar ≃ₐ[real 5] Qbar)) (hd : Dense (DenseFrobeniusPromotion.conjugates S))
    (hu : ∀ g ∈ S, ∃ x : 𝓞 E,
      algebraMap ((𝓞 E) ⧸ P) L (Ideal.Quotient.mk P x) = (r g).trace) :
    E ≤ real 5 ∧
    (Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9) ∧
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L))
      (s : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) ((𝓞 E) ⧸ P)),
      ∀ g, (s g).map (algebraMap ((𝓞 E) ⧸ P) L) =
        LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
  have he : E ≤ real 5 := gen.le.trans (algebraic_traces_in_real_field m A t ho ht a ha)
  exact ⟨he,residue_card_of_trace_containment E he P,
    level_five_residue_realization P r hr hirr S hd hu⟩

end
end PaperIII.Terminal
