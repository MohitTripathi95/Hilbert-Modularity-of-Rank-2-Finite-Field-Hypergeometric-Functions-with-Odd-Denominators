import PaperIII.ActualEuler

/-! Step 3 of prop:Euler-direct-congruence: Gauss--Jacobi factors.
Mathlib's genuine Gauss and Jacobi sums are used, not an abstract
hypergeometric function. The GPRV motivic comparison is still open. -/
namespace PaperIII
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]

theorem gauss_reflection_actual (chi : MulChar F K) (psi : AddChar F K)
    (hc : chi ≠ 1) (hp : psi.IsPrimitive) :
    gaussSum chi psi * gaussSum chi⁻¹ psi =
      chi (-1) * (Fintype.card F : K) := by
  rw [← mul_gaussSum_inv_eq_gaussSum chi⁻¹ psi, mul_left_comm,
    gaussSum_mul_gaussSum_eq_card hc hp, MulChar.inv_apply', inv_neg_one]

/-- Standard Gauss--Jacobi formula, including a trivial individual
character, when the product is nontrivial. -/
theorem jacobi_product_nontrivial (A B : MulChar F K) (psi : AddChar F K)
    (hq : (Fintype.card F : K) ≠ 0)
    (hp : psi.IsPrimitive) (hab : A*B ≠ 1) :
    jacobiSum A B = gaussSum A psi * gaussSum B psi / gaussSum (A*B) psi :=
  jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hq hab hp

/-- The exceptional product-trivial case is treated separately. -/
theorem jacobi_inverse_exception (A : MulChar F K) (ha : A ≠ 1) :
    jacobiSum A A⁻¹ = -A (-1) :=
  jacobiSum_nontrivial_inv ha

theorem gauss_trivial_factor (psi : AddChar F K) (hp : psi ≠ 1) :
    gaussSum (1 : MulChar F K) psi = -1 :=
  gaussSum_one_left hp

/-- Odd-order characters contribute no sign at -1, even in characteristic two. -/
theorem odd_order_character_neg_one (A : MulChar F K) (N : ℕ)
    (hN : Odd N) (ha : A^N = 1) : A (-1) = 1 := by
  have hs : A (-1) ^ 2 = 1 := by
    rw [pow_two, ← map_mul, neg_mul_neg, one_mul, map_one]
  have hn : A (-1) ^ N = 1 :=
    actualChar_root_value A N ha (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨k,hk⟩ := hN
  rw [hk, pow_add, pow_mul, hs, one_pow, one_mul, pow_one] at hn
  exact hn

/-- Exact cancellation of the two signs and all four Gauss factors
once the uniform GPRV Jacobi identity is supplied. This is a factor
assembly lemma, not proof of the uniform identity. -/
theorem gprv_factor_assembly (A phi : MulChar F K) (psi : AddChar F K)
    (hs : A (-1) = 1)
    (h1 : jacobiSum (A*phi) A⁻¹ =
      (A*phi) (-1) * (gaussSum (A*phi) psi * gaussSum phi⁻¹ psi /
        gaussSum A psi))
    (h2 : jacobiSum phi⁻¹ A =
      phi⁻¹ (-1) * (gaussSum phi⁻¹ psi * gaussSum (A⁻¹*phi) psi /
        gaussSum A⁻¹ psi)) :
    jacobiSum (A*phi) A⁻¹ * jacobiSum phi⁻¹ A =
      (gaussSum (A*phi) psi * gaussSum (A⁻¹*phi) psi *
        gaussSum phi⁻¹ psi ^ 2) / (gaussSum A psi * gaussSum A⁻¹ psi) := by
  have hsign : (A*phi) (-1) * phi⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_assoc, mul_inv_cancel, mul_one, hs]
  rw [h1,h2]
  calc
    _ = ((A*phi) (-1) * phi⁻¹ (-1)) *
        ((gaussSum (A*phi) psi * gaussSum phi⁻¹ psi / gaussSum A psi) *
          (gaussSum phi⁻¹ psi * gaussSum (A⁻¹*phi) psi / gaussSum A⁻¹ psi)) := by ring
    _ = _ := by rw [hsign, one_mul, div_mul_div_comm]; congr 1 <;> ring

end
end PaperIII
