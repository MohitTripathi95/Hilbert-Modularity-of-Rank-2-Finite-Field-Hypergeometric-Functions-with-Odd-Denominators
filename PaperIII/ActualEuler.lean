import PaperIII.CharacterReduction
import PaperIII.EulerCongruence

/-! Steps 1 and 4 of prop:Euler-direct-congruence.
Actual Mathlib multiplicative characters, including their zero extension.
The three-factor Euler expression follows the author's supplied AxiomProver
archive (Hypergeometric/EulerSum.lean). The prime-ideal congruence uses
the previously audited complete-block reduction lemmas. -/
namespace PaperIII

open scoped NumberField
attribute [local instance] Ideal.Quotient.field
set_option autoImplicit false

noncomputable section

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- Actual character sum S(t), with the Mathlib zero-at-zero convention. -/
def actualEulerS (A : MulChar F R) (t : F) : R :=
  ∑ x : F, A x * A⁻¹ (1-x) * A (1-t*x)

/-- Actual integral ratio sum T, with the exceptional x=1 omitted. -/
def actualEulerT (A : MulChar F R) (t : F) : R := by
  classical
  exact - ∑ x ∈ Finset.univ.filter (fun x : F => x ≠ 1),
    A (x * (1-t*x) / (1-x))

/-- The ratio expression and the three-factor expression agree at every
point, including the branch points, under totalized field division. -/
theorem actualEuler_integrand (A : MulChar F R) (t x : F) :
    A (x * (1-t*x) / (1-x)) = A x * A⁻¹ (1-x) * A (1-t*x) := by
  simp only [div_eq_mul_inv, map_mul, ← MulChar.inv_apply']
  ring

/-- Step 1: T=-S, with the x=1 term vanishing. -/
theorem actualEulerT_eq_neg_S (A : MulChar F R) (t : F) :
    actualEulerT A t = -actualEulerS A t := by
  classical
  unfold actualEulerT actualEulerS
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 1
  · subst x
    simp [MulChar.map_zero]
  · simp only [if_pos hx, actualEuler_integrand]

/-- Powers of a genuine multiplicative character agree with the
zero-extended pointwise powers, including exponent zero. -/
theorem actualChar_pow_apply (chi : MulChar F R) (n : ℕ) (x : F) :
    (chi ^ n) x = zeroExtendedPower chi n x := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [zeroExtendedPower, MulChar.map_zero]
  · simp only [zeroExtendedPower, if_neg hx]
    exact MulChar.pow_apply_coe chi n (Units.mk0 x hx)

/-- Reconcile the verified pointwise sum with the actual MulChar sum. -/
theorem actualEulerT_pow_eq (chi : MulChar F R) (n : ℕ) (t : F) :
    actualEulerT (chi ^ n) t = blockEulerSum chi n t := by
  classical
  unfold actualEulerT blockEulerSum
  congr 1
  exact Finset.sum_congr rfl fun x _ => actualChar_pow_apply chi n _

/-- The order of a character controls the order of every nonzero value. -/
theorem actualChar_root_value (chi : MulChar F R) (N : ℕ)
    (hchi : chi ^ N = 1) (x : F) (hx : x ≠ 0) : chi x ^ N = 1 := by
  let u : Fˣ := Units.mk0 x hx
  have h := MulChar.pow_apply_coe chi N u
  rw [hchi, MulChar.one_apply_coe] at h
  exact h.symm

/-- Step 4: compatibility of actual source and target characters modulo
every maximal ideal containing ell. No division by q-1 occurs. -/
theorem actualEulerT_mod_prime (chi : MulChar F R) (ell a d m b : ℕ)
    (hell : ell.Prime) (hchi : chi ^ (ell^a*d) = 1)
    (hm : m % d = (ell^a*b) % d)
    (P : Ideal R) [P.IsMaximal] (hP : (ell : R) ∈ P) (t : F) :
    Ideal.Quotient.mk P (actualEulerT (chi^m) t) =
      Ideal.Quotient.mk P (actualEulerT ((chi^(ell^a))^b) t) := by
  letI : Fact ell.Prime := ⟨hell⟩
  have hzero : (ell : R ⧸ P) = 0 := by
    simpa only [map_natCast] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr hP :
        Ideal.Quotient.mk P (ell : R) = 0)
  letI : CharP (R ⧸ P) ell := (CharP.charP_iff_prime_eq_zero hell).mpr hzero
  rw [← pow_mul, actualEulerT_pow_eq, actualEulerT_pow_eq]
  exact blockEulerSum_reduction (Ideal.Quotient.mk P) ell a d m b chi
    (actualChar_root_value chi _ hchi) hm t

/-- In particular, the congruence holds for algebraic-integer-valued
characters in any common cyclotomic number field K. -/
theorem actualEulerT_ringOfIntegers_congruence
    {K : Type*} [Field K] [NumberField K]
    (chi : MulChar F (𝓞 K)) (ell a d m b : ℕ)
    (hell : ell.Prime) (hchi : chi ^ (ell^a*d) = 1)
    (hm : m % d = (ell^a*b) % d)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (ell : 𝓞 K) ∈ P) (t : F) :
    actualEulerT (chi^m) t - actualEulerT ((chi^(ell^a))^b) t ∈ P := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, actualEulerT_mod_prime chi ell a d m b hell hchi hm P hP t, sub_self]

end
end PaperIII
