import Mathlib

/-! Integral finite-sum component of Proposition
`prop:Euler-direct-congruence`, Step 4.
The actual cyclotomic character reductions must be established separately. -/
namespace PaperIII

open scoped BigOperators
set_option autoImplicit false

/-- Negative finite Euler sum of the three zero-extended character factors. -/
def eulerSum {X R : Type*} [Fintype X] [Ring R]
    (A B C : X → R) : R :=
  - ∑ x, A x * B x * C x

/-- Reduction of the integral sum uses no division by the field size minus one. -/
theorem eulerSum_reduction {X R S : Type*} [Fintype X] [CommRing R]
    [CommRing S] (red : R →+* S) (A B C A' B' C' : X → R)
    (hA : ∀ x, red (A x) = red (A' x))
    (hB : ∀ x, red (B x) = red (B' x))
    (hC : ∀ x, red (C x) = red (C' x)) :
    red (eulerSum A B C) = red (eulerSum A' B' C') := by
  classical
  simp only [eulerSum, map_neg, map_sum, map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [hA x, hB x, hC x]

end PaperIII
