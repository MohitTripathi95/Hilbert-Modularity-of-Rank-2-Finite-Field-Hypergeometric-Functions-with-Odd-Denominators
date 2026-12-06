import PaperIII.FullOrthogonality
import PaperIII.UniformGPRV
import PaperIII.CyclotomicCharacters

/-! Exact characteristic-zero normalization of the displayed Gauss sum,
using the proved full orthogonality and uniform Jacobi identity.
No assumption of Fourier orthogonality remains. The effective motivic
Frobenius comparison is a separate obligation of the active proposition. -/
namespace PaperIII
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [CharZero K]
  [HasEnoughRootsOfUnity K (Monoid.exponent Fˣ)] [Fintype (MulChar F K)]

theorem actualEulerT_eq_gprvGaussRankTwo_full [DecidableEq F]
    (A : MulChar F K) (psi : AddChar F K) (t : F) (ht : t ≠ 0)
    (hp : psi.IsPrimitive) (hpsi : psi ≠ 1) (ha : A ≠ 1) (hs : A (-1) = 1) :
    actualEulerT A t = gprvGaussRankTwo A psi t :=
  actualEulerT_eq_gprvGaussRankTwo A psi t ht hp hpsi ha hs
    (full_character_orthogonality t ht)

/-- Odd primitive numerator specializes the exact Gauss formula to the
symmetric datum, with nontriviality and the sign proved rather than assumed. -/
theorem primitiveEulerT_eq_gprvGaussRankTwo [DecidableEq F]
    (chi : MulChar F K) (N m : ℕ) (hN : 1 < N) (ho : Odd N)
    (hc : orderOf chi = N) (hm : m.Coprime N)
    (psi : AddChar F K) (t : F) (ht : t ≠ 0)
    (hp : psi.IsPrimitive) (hpsi : psi ≠ 1) :
    actualEulerT (chi^m) t = gprvGaussRankTwo (chi^m) psi t := by
  have horder := primitive_character_power_order chi N m hc hm
  have ha : chi^m ≠ 1 := by
    intro h
    rw [h, orderOf_one] at horder
    omega
  have hpow : (chi^m)^N = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one _
  exact actualEulerT_eq_gprvGaussRankTwo_full (chi^m) psi t ht hp hpsi ha
    (odd_order_character_neg_one (chi^m) N ho hpow)

end
end PaperIII
