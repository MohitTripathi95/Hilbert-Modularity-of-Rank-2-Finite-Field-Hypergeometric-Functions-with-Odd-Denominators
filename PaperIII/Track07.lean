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

end PaperIII.Inert51
