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


open EulerTwistedFibreCount

/-- Count the simultaneous horizontal and vertical twisted Frobenius
equations on the actual geometric Kummer fibre above a base-field
point of the normalized Euler chart. Vertical roots are taken in the
algebraic closure, not only among the rational points of the fibre. -/
noncomputable def normalizedInertFixedCount {F : Type*} [Field F] [Fintype F]
    (N Q m : ℕ) (t x z : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y : Fibre N ((GPRVInversionChart.eulerRatio t x)^m) =>
    x^Q = (t*x)⁻¹ ∧
      (y : AlgebraicClosure F)^Q =
        algebraMap F (AlgebraicClosure F) z * (y : AlgebraicClosure F)⁻¹)).card

/-- Exact fixed-point count on a geometric vertical fibre of the
branch-free normalized Euler model. No Lefschetz or descent
hypothesis is being asserted here. -/
theorem normalized_inert_geometric_fibre_count {F : Type*} [Field F] [Fintype F]
    (N Q d m : ℕ) (hQ : Q+1 = N*d) (hn : (N : F) ≠ 0)
    (t x z : F) (ht : t ≠ 0) (hx : x ≠ 0)
    (h₁ : 1-x ≠ 0) (h₂ : 1-t*x ≠ 0) :
    normalizedInertFixedCount N Q m t x z =
      @ite ℕ (x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d))
        (Classical.propDecidable _) N 0 := by
  classical
  have hn0 : N ≠ 0 := fun hz => hn (by simp [hz])
  have hr : GPRVInversionChart.eulerRatio t x ≠ 0 :=
    div_ne_zero (mul_ne_zero hx h₂) h₁
  have ha : (GPRVInversionChart.eulerRatio t x)^m ≠ 0 := pow_ne_zero m hr
  have hhor : x^Q = (t*x)⁻¹ ↔ x^(Q+1) = t⁻¹ := by
    constructor
    · intro h
      rw [pow_succ,h,mul_inv,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    · exact norm_fibre_frobenius Q t x ht
  have hvert (y : Fibre N ((GPRVInversionChart.eulerRatio t x)^m)) :
      (y : AlgebraicClosure F)^Q =
          algebraMap F (AlgebraicClosure F) z * (y : AlgebraicClosure F)⁻¹ ↔
        z = (GPRVInversionChart.eulerRatio t x)^(m*d) := by
    have hy := fibre_nonzero N _ hn0 ha y
    rw [pow_mul (GPRVInversionChart.eulerRatio t x) m d,
      ← inert_fibre_fixed_iff N Q d _ z hQ y]
    constructor
    · intro he
      rw [pow_succ,he,mul_assoc,inv_mul_cancel₀ hy,mul_one]
    · intro he
      apply mul_right_cancel₀ hy
      rw [← pow_succ,he,mul_assoc,inv_mul_cancel₀ hy,mul_one]
  unfold normalizedInertFixedCount
  simp_rw [hhor,hvert]
  by_cases h : x^(Q+1) = t⁻¹ ∧ z = (GPRVInversionChart.eulerRatio t x)^(m*d)
  · simp [h,fibre_card N _ hn ha]
  · simp [h]

end PaperIII.Inert51
