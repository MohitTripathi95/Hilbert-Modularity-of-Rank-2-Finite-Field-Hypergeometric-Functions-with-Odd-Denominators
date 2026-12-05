import Mathlib

/-! The integral character-reduction argument in
Proposition `prop:Euler-direct-congruence`, Step 4.
The coefficient ring and residue homomorphism are explicit. -/
namespace PaperIII

set_option autoImplicit false

/-- A prime-power root of unity is trivial in a field of that characteristic. -/
theorem primePowerRoot_eq_one {k : Type*} [Field k] (p a : ℕ)
    [Fact p.Prime] [CharP k p] (u : k)
    (hu : u ^ (p ^ a) = 1) : u = 1 := by
  have h : (u - 1) ^ (p ^ a) = 0 := by
    rw [sub_pow_char_pow, hu, one_pow, sub_self]
  by_contra hne
  exact (pow_ne_zero _ (sub_ne_zero.mpr hne)) h

/-- Reduction kills the entire characteristic-primary factor of a root. -/
theorem reduce_root_order {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (p a d : ℕ) [Fact p.Prime] [CharP k p]
    (z : R) (hz : z ^ (p ^ a * d) = 1) :
    red z ^ d = 1 := by
  apply primePowerRoot_eq_one p a
  rw [← pow_mul, mul_comm d (p ^ a), ← map_pow, hz, map_one]

/-- Powers of a root depend only on the exponent modulo its annihilating order. -/
theorem power_mod_of_root {k : Type*} [Monoid k] (u : k) (d n : ℕ)
    (hu : u ^ d = 1) : u ^ n = u ^ (n % d) := by
  calc
    u ^ n = u ^ (n % d + d * (n / d)) := by rw [Nat.mod_add_div]
    _ = u ^ (n % d) := by rw [pow_add, pow_mul, hu, one_pow, mul_one]

/-- The two transported character powers have identical residues. -/
theorem block_character_reduction {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (p a d m b : ℕ) [Fact p.Prime] [CharP k p]
    (z : R) (hz : z ^ (p ^ a * d) = 1)
    (hm : m % d = (p ^ a * b) % d) :
    red (z ^ m) = red (z ^ (p ^ a * b)) := by
  have h := reduce_root_order red p a d z hz
  rw [map_pow, map_pow, power_mod_of_root (red z) d m h,
    power_mod_of_root (red z) d (p ^ a * b) h, hm]

/-- Every character power is extended by zero, including the trivial power. -/
noncomputable def zeroExtendedPower {F R : Type*} [Field F] [CommRing R]
    (theta : F → R) (n : ℕ) (x : F) : R := by
  classical
  exact if x = 0 then 0 else theta x ^ n

theorem zeroExtendedPower_reduction {F R k : Type*} [Field F]
    [CommRing R] [Field k] (red : R →+* k) (p a d m b : ℕ)
    [Fact p.Prime] [CharP k p] (theta : F → R)
    (hroot : ∀ x : F, x ≠ 0 → theta x ^ (p ^ a * d) = 1)
    (hm : m % d = (p ^ a * b) % d) (x : F) :
    red (zeroExtendedPower theta m x) =
      red (zeroExtendedPower theta (p ^ a * b) x) := by
  classical
  by_cases hx : x = 0
  · simp [zeroExtendedPower, hx]
  · simp only [zeroExtendedPower, if_neg hx]
    exact block_character_reduction red p a d m b (theta x) (hroot x hx) hm

/-- Integral Euler sum in the manuscript's ratio form; x=1 is omitted. -/
noncomputable def blockEulerSum {F R : Type*} [Field F] [Fintype F]
    [CommRing R] (theta : F → R) (n : ℕ) (t : F) : R := by
  classical
  exact - ∑ x ∈ Finset.univ.filter (fun x : F => x ≠ 1),
    zeroExtendedPower theta n (x * (1 - t * x) / (1 - x))

/-- Integral complete-block congruence, for the indicated character values.
No Gauss-sum denominator is used. The source and target character labels
are m and p^a*b respectively, in the same coefficient ring. -/
theorem blockEulerSum_reduction {F R k : Type*} [Field F] [Fintype F]
    [CommRing R] [Field k] (red : R →+* k) (p a d m b : ℕ)
    [Fact p.Prime] [CharP k p] (theta : F → R)
    (hroot : ∀ x : F, x ≠ 0 → theta x ^ (p ^ a * d) = 1)
    (hm : m % d = (p ^ a * b) % d) (t : F) :
    red (blockEulerSum theta m t) =
      red (blockEulerSum theta (p ^ a * b) t) := by
  classical
  simp only [blockEulerSum, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact zeroExtendedPower_reduction red p a d m b theta hroot hm _

end PaperIII
