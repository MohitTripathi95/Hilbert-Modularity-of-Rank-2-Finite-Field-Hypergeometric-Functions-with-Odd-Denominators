import PaperIII.GaussNormalization
import PaperIII.EulerFourier

/-! Campaign B: uniform GPRV Lemma 6.21 identity and exact rank-two
Gauss factors. All exceptional Fourier indices are included.
The motivic realization comparison is not proved by these identities. -/
namespace PaperIII
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]

theorem character_neg_one_sq (A : MulChar F K) : A (-1)^2 = 1 := by
  rw [pow_two, ← map_mul, neg_mul_neg, one_mul, map_one]

/-- Uniform Jacobi identity with only the second character nontrivial. -/
theorem gprv_uniform_jacobi (A B : MulChar F K) (psi : AddChar F K)
    (hq : (Fintype.card F : K) ≠ 0) (hp : psi.IsPrimitive)
    (hpsi : psi ≠ 1) (hb : B ≠ 1) :
    jacobiSum A B = A (-1) *
      (gaussSum A psi * gaussSum (A*B)⁻¹ psi / gaussSum B⁻¹ psi) := by
  have hb' : B⁻¹ ≠ 1 := by simpa using hb
  have hgb := gaussSum_ne_zero_of_nontrivial hq hb' hp
  by_cases hab : A*B = 1
  · have hB : B = A⁻¹ := by
      calc B = A⁻¹ * (A*B) := by group
           _ = A⁻¹ := by rw [hab,mul_one]
    have ha : A ≠ 1 := by
      intro h
      apply hb
      rw [hB,h,inv_one]
    subst B
    rw [jacobiSum_nontrivial_inv ha, mul_inv_cancel, inv_one,
      gaussSum_one_left hpsi, inv_inv]
    have hga := gaussSum_ne_zero_of_nontrivial hq ha hp
    field_simp [hga]
  · have hgab := gaussSum_ne_zero_of_nontrivial hq hab hp
    have hrB := gauss_reflection_actual B psi hb hp
    have hrAB := gauss_reflection_actual (A*B) psi hab hp
    have hsign : A (-1) * (A*B) (-1) = B (-1) := by
      rw [MulChar.mul_apply, ← mul_assoc, ← pow_two, character_neg_one_sq, one_mul]
    rw [jacobi_product_nontrivial A B psi hq hp hab]
    apply (div_eq_iff hgab).2
    rw [mul_comm _ (gaussSum (A*B) psi), ← mul_assoc]
    -- Multiply through only by the nonzero Gauss factors in K.
    field_simp [hgb, hgab]
    calc
      _ = gaussSum A psi * (gaussSum B psi * gaussSum B⁻¹ psi) := by ring
      _ = gaussSum A psi * (B (-1) * (Fintype.card F : K)) := by rw [hrB]
      _ = gaussSum A psi * (A (-1) * ((A*B) (-1) * (Fintype.card F : K))) := by rw [← mul_assoc (A (-1)) ((A*B) (-1)), hsign]; ring
      _ = _ := by rw [← hrAB]; ring

theorem gprv_all_fourier_factors (A phi : MulChar F K) (psi : AddChar F K)
    (hq : (Fintype.card F : K) ≠ 0) (hp : psi.IsPrimitive)
    (hpsi : psi ≠ 1) (ha : A ≠ 1) (hs : A (-1) = 1) :
    jacobiSum (A*phi) A⁻¹ * jacobiSum phi⁻¹ A =
      (gaussSum (A*phi) psi * gaussSum (A⁻¹*phi) psi *
        gaussSum phi⁻¹ psi ^ 2) / (gaussSum A psi * gaussSum A⁻¹ psi) := by
  have hai : A⁻¹ ≠ 1 := by simpa using ha
  apply gprv_factor_assembly A phi psi hs
  · have h := gprv_uniform_jacobi (A*phi) A⁻¹ psi hq hp hpsi hai
    have he : A*phi*A⁻¹ = phi := by rw [mul_comm A phi, mul_assoc, mul_inv_cancel, mul_one]
    simpa only [he, inv_inv] using h
  · have h := gprv_uniform_jacobi phi⁻¹ A psi hq hp hpsi ha
    have he : (phi⁻¹*A)⁻¹ = A⁻¹*phi := by group
    simpa only [he] using h

/-- The rank-two GPRV equation (34) after its lower Gauss factors and
even-rank sign have been simplified. -/
def gprvGaussRankTwo [Fintype (MulChar F K)] (A : MulChar F K)
    (psi : AddChar F K) (t : F) : K :=
  (∑ phi : MulChar F K,
      (gaussSum (A*phi) psi * gaussSum (A⁻¹*phi) psi *
        gaussSum phi⁻¹ psi ^ 2) / (gaussSum A psi * gaussSum A⁻¹ psi) * phi t) /
    (1 - (Fintype.card F : K))

/-- Exact T=H for the displayed Gauss expression, conditional only on
the full orthogonality premise (Campaign A will discharge this). -/
theorem actualEulerT_eq_gprvGaussRankTwo [DecidableEq F]
    [Fintype (MulChar F K)] [CharZero K]
    (A : MulChar F K) (psi : AddChar F K) (t : F) (ht : t ≠ 0)
    (hp : psi.IsPrimitive) (hpsi : psi ≠ 1) (ha : A ≠ 1) (hs : A (-1) = 1)
    (hortho : ∀ u : F, (∑ phi : MulChar F K, phi⁻¹ u * phi t) =
      if u = t then (Fintype.card F : K)-1 else 0) :
    actualEulerT A t = gprvGaussRankTwo A psi t := by
  have hq : (Fintype.card F : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [actualEulerT_eq_neg_S, actualEulerFourier_inversion A t ht hortho,
    gprvGaussRankTwo, ← neg_sub (Fintype.card F : K) 1, div_neg]
  simp_rw [gprv_all_fourier_factors A _ psi hq hp hpsi ha hs]

end
end PaperIII
