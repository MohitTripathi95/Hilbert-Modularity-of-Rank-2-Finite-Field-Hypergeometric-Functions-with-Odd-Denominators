import PaperIII.UniformGPRV
import PaperIII.Manuscript42

/-! Proposition 14: independent formulations of the two finite-field
normalizations. The GPRV rank-two factor is expanded before simplifying
the integral lower parameters. This is a finite-sum identity, not an
assertion of the motivic Frobenius trace theorem. -/
namespace PaperIII.Manuscript14Normalization
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]
  [CharZero K] [Fintype (MulChar F K)]

def gprvSymmetricTerm (A phi : MulChar F K) (psi : AddChar F K) (t : F) : K :=
  (gaussSum (A*phi) psi * gaussSum phi⁻¹ psi /
    (gaussSum A psi * gaussSum (1 : MulChar F K) psi)) *
  (gaussSum (A⁻¹*phi) psi * gaussSum phi⁻¹ psi /
    (gaussSum A⁻¹ psi * gaussSum (1 : MulChar F K) psi)) *
  phi (((-1 : F)^2)*t)

def gprvSymmetricValue (A : MulChar F K) (psi : AddChar F K) (t : F) : K :=
  (∑ phi : MulChar F K, gprvSymmetricTerm A phi psi t) /
    (1-(Fintype.card F : K))

def mcCarthySymmetricValue (A : MulChar F K) (psi : AddChar F K) (t : F) : K :=
  (-1 / ((Fintype.card F : K)-1)) *
    ∑ phi : MulChar F K,
      (gaussSum (A*phi) psi * gaussSum (A⁻¹*phi) psi *
        gaussSum phi⁻¹ psi ^ 2) / (gaussSum A psi * gaussSum A⁻¹ psi) * phi t

theorem symmetric_term (A phi : MulChar F K) (psi : AddChar F K)
    (hpsi : psi ≠ 1) (t : F) :
    gprvSymmetricTerm A phi psi t =
      (gaussSum (A*phi) psi * gaussSum (A⁻¹*phi) psi *
        gaussSum phi⁻¹ psi ^ 2) / (gaussSum A psi * gaussSum A⁻¹ psi) * phi t := by
  unfold gprvSymmetricTerm
  rw [gaussSum_one_left hpsi,neg_one_sq,one_mul]
  simp only [div_mul_div_comm]
  congr 1
  congr 1 <;> ring

theorem exact_gprv_rank_two (A : MulChar F K) (psi : AddChar F K)
    (hpsi : psi ≠ 1) (t : F) :
    gprvSymmetricValue A psi t = gprvGaussRankTwo A psi t := by
  unfold gprvSymmetricValue gprvGaussRankTwo
  congr 1
  apply Finset.sum_congr rfl
  intro phi _
  exact symmetric_term A phi psi hpsi t

theorem exact_mccarthy_gprv (A : MulChar F K) (psi : AddChar F K)
    (hpsi : psi ≠ 1) (t : F) :
    gprvSymmetricValue A psi t = mcCarthySymmetricValue A psi t := by
  rw [exact_gprv_rank_two A psi hpsi t]
  unfold gprvGaussRankTwo mcCarthySymmetricValue
  rw [show (1-(Fintype.card F : K)) = -((Fintype.card F : K)-1) by ring]
  rw [div_neg,neg_div,div_eq_mul_inv,div_eq_mul_inv,neg_one_mul]
  ring

end
end PaperIII.Manuscript14Normalization
