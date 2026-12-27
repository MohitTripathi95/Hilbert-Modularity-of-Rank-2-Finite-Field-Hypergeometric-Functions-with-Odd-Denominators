import PaperIII.RevisedInertFibreCount

-- Trace formulas | 1.1, 5.1
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Inert51
open RevisedInertFibreCount

-- Sum over the norm fibre only after projecting to the deck character.
theorem inert_projected_sum {F L : Type*} [Field F] [Fintype F] [Field L]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hn : (N : F) ≠ 0) (hl : (N : L) ≠ 0)
    (D S : Finset F) (R : F → F) (w : F → L)
    (ha : ∀ x ∈ D, R x ≠ 0) (hs : ∀ x ∈ D, R x ^ (m*d) ∈ S) :
    -((N : L)⁻¹ * ∑ x ∈ D, ∑ z ∈ S, w z * (inertCount N Q (R x ^ m) z : L)) =
      -(∑ x ∈ D, w (R x ^ (m*d))) := by
  rw [Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x hx
  have h : (R x ^ m)^d ∈ S := by rw [← pow_mul]; exact hs x hx
  rw [inert_weighted_fibre N Q d _ hn (pow_ne_zero m (ha x hx)) hQ S h w,
    ← pow_mul, mul_comm (w _), inv_mul_cancel_left₀ hl]

-- A signed trace and its square give different sequences at inert places.
theorem inert_power_step {L : Type*} [Field L] (a b T Q : L)
    (ht : a+b = T) (hd : a*b = Q) (r : ℕ) :
    a^(2*(r+2)) + b^(2*(r+2)) =
      (T^2-2*Q)*(a^(2*(r+1)) + b^(2*(r+1))) -
      Q^2*(a^(2*r) + b^(2*r)) := by
  rw [← ht,← hd, Nat.mul_add 2 r 2, Nat.mul_add 2 r 1]
  simp only [pow_add]
  ring


/-- Actual two-coordinate fixed-point equations on the normalized Euler
chart, in the convention Frobenius = deck(z) after inversion.
The horizontal coordinate lies in the norm fibre; the vertical
coordinate then determines the unique deck value. The geometric
Lefschetz sign and descent comparison are not part of this statement. -/
theorem inert_normalized_fixed_iff {F : Type*} [Field F] [Fintype F]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hN : N ≠ 0)
    (t x Y z : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h₁ : 1-x ≠ 0) (h₂ : 1-t*x ≠ 0)
    (hY : Y^N = (GPRVInversionChart.eulerRatio t x)^m) :
    (x^Q = (t*x)⁻¹ ∧ Y^Q = z*Y⁻¹) ↔
      (x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d)) := by
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h₂) h₁
  have hy : Y ≠ 0 := by
    intro h
    rw [h,zero_pow hN] at hY
    exact (pow_ne_zero m hr) hY.symm
  have hv : Y^(Q+1) = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    rw [hQ,pow_mul,hY,← pow_mul]
  constructor
  · rintro ⟨hxq,hyq⟩
    constructor
    · rw [pow_succ,hxq,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · calc
        z = Y^Q * Y := by rw [hyq,mul_assoc,inv_mul_cancel₀ hy,mul_one]
        _ = _ := by rw [← pow_succ,hv]
  · rintro ⟨hnorm,rfl⟩
    constructor
    · exact norm_fibre_frobenius Q t x ht hnorm
    · apply mul_right_cancel₀ hy
      rw [← pow_succ,hv,mul_assoc,inv_mul_cancel₀ hy,mul_one]

end PaperIII.Inert51
