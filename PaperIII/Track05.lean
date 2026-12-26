import PaperIII.MixedJacobi31

namespace PaperIII.Mixed31
noncomputable section
open scoped Classical
variable {F K : Type*} [Field F] [Fintype F] [Field K]

theorem paired_gauss (A C χ : MulChar F K) (ψ : AddChar F K)
    (hp : ψ.IsPrimitive) (hq : (Fintype.card F : K) ≠ 0)
    (hne : A ≠ C) (ha : A (-1) = 1) (hc : C (-1) = 1) :
    jacobiSum (A*χ) (C⁻¹*χ⁻¹) * jacobiSum (A⁻¹*χ) (C*χ⁻¹) =
      (gaussSum (A*χ) ψ * gaussSum (A⁻¹*χ) ψ *
       gaussSum (C⁻¹*χ⁻¹) ψ * gaussSum (C*χ⁻¹) ψ) / (Fintype.card F : K) := by
  have hd : A*C⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.mp e)
  have e₁ : A*χ*(C⁻¹*χ⁻¹) = A*C⁻¹ := by
    rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
  have e₂ : A⁻¹*χ*(C*χ⁻¹) = (A*C⁻¹)⁻¹ := by
    rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, mul_comm]
  have hd' : (A*C⁻¹)⁻¹ ≠ 1 := by
    intro h
    apply hd
    have h' := congrArg (fun z : MulChar F K => z⁻¹) h
    simpa only [inv_inv, inv_one] using h'
  have hsign : (A*C⁻¹) (-1) = 1 := by
    rw [MulChar.mul_apply, MulChar.inv_apply', inv_neg_one, ha, hc, one_mul]
  rw [jacobi_product_nontrivial _ _ ψ hq hp (show A*χ*(C⁻¹*χ⁻¹) ≠ 1 by rw [e₁]; exact hd),
      jacobi_product_nontrivial _ _ ψ hq hp (show A⁻¹*χ*(C*χ⁻¹) ≠ 1 by rw [e₂]; exact hd'),
      e₁,e₂,div_mul_div_comm,gauss_reflection_actual _ ψ hd hp,hsign,one_mul]
  ring

theorem mixed_denominator (A C : MulChar F K) (ψ : AddChar F K)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hne : A ≠ C)
    (ha : A (-1) = 1) (hc : C (-1) = 1) :
    gaussSum A ψ * gaussSum A⁻¹ ψ * gaussSum C ψ * gaussSum C⁻¹ ψ =
      (Fintype.card F : K) * (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) := by
  rw [mul_assoc (gaussSum A ψ * gaussSum A⁻¹ ψ)]
  by_cases hA : A = 1
  · have hC : C ≠ 1 := fun h => hne (hA.trans h.symm)
    rw [gauss_reflection_actual C ψ hC hp,hc,hA,inv_one,gauss_trivial_factor ψ hψ]
    simp
  rw [gauss_reflection_actual A ψ hA hp,ha,one_mul]
  by_cases hC : C = 1
  · rw [hC,inv_one,gauss_trivial_factor ψ hψ]
    simp
  rw [gauss_reflection_actual C ψ hC hp,hc,one_mul,if_pos ⟨hA,hC⟩]

-- No exceptional Fourier indices are removed.
theorem mixedEuler_jacobi [Fintype (MulChar F K)]
    (A C : MulChar F K) (ψ : AddChar F K) (t : F)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    (hne : A ≠ C) (ha : A (-1) = 1) (hc : C (-1) = 1) :
    mixedEuler A C ψ t =
      (∑ χ : MulChar F K, jacobiSum (A*χ) (C⁻¹*χ⁻¹) *
       jacobiSum (A⁻¹*χ) (C*χ⁻¹) * χ t) / (1-(Fintype.card F : K)) := by
  have scale : (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) ≠ 0 := by
    split
    · exact hq
    · exact one_ne_zero
  unfold mixedEuler
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : K => z / (1-(Fintype.card F : K)))
  apply Finset.sum_congr rfl
  intro χ _
  rw [paired_gauss A C χ ψ hp hq hne ha hc, mixed_denominator A C ψ hp hψ hne ha hc]
  field_simp [scale,hq] <;> ring

end
end PaperIII.Mixed31
