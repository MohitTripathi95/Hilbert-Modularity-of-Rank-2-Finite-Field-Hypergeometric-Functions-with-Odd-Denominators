import PaperIII.NormalizationIntegration
import PaperIII.Manuscript42
import PaperIII.ManuscriptFields
/-! Actual finite sums and level-five trace arithmetic. Motive and elliptic
cohomology trace identifications, and level-five descent remain open. -/
namespace PaperIII.TrackBNormalization
open LemmaParameters NearTermBCM Manuscript42
noncomputable section

theorem symmetric_character_normalization {F K : Type*} [Field F] [Fintype F]
    [Field K] [CharZero K] [DecidableEq F]
    [HasEnoughRootsOfUnity K (Monoid.exponent Fˣ)] [Fintype (MulChar F K)]
    (chi : MulChar F K) (N m : ℕ) (hN : 1 < N) (ho : Odd N)
    (hc : orderOf chi = N) (hm : m.Coprime N)
    (psi : AddChar F K) (t : F) (ht : t ≠ 0)
    (hp : psi.IsPrimitive) (hpsi : psi ≠ 1) :
    actualEulerS (chi^m) t = -gprvGaussRankTwo (chi^m) psi t := by
  have h := primitiveEulerT_eq_gprvGaussRankTwo chi N m hN ho hc hm psi t ht hp hpsi
  rw [actualEulerT_eq_neg_S] at h
  exact neg_eq_iff_eq_neg.mp h

theorem three_normalized_sums_agree {F K : Type*} [Field F] [Fintype F] [Field K]
    (omega : MulChar F K) (psi : AddChar F K)
    (hw : orderOf omega = Fintype.card F - 1) (t : F) :
    let n := Fintype.card F - 1
    let h : ℤ := (n : ℤ) / 3
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n, gprvTerm omega psi h (2*h) n n j t) =
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n, bcmTerm omega psi h (2*h) n n j t) := by
  dsimp
  have h := bcm_gprv_normalization omega psi hw t
  exact h.2.1.trans h.2.2.symm

theorem fifth_root_trace_quadratic {K : Type*} [Field K]
    {z : K} (hz : IsPrimitiveRoot z 5) :
    (z + z⁻¹)^2 + (z + z⁻¹) - 1 = 0 := by
  have h0 : z ≠ 0 := hz.ne_zero (by decide)
  have h1 : z ≠ 1 := by
    intro h
    have he := hz.eq_orderOf
    rw [h, orderOf_one] at he
    omega
  have hs : z^4+z^3+z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^4+z^3+z^2+z+1) = 0 by
      linear_combination hz.pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr h1
  field_simp [h0]
  linear_combination hs

end
end PaperIII.TrackBNormalization
