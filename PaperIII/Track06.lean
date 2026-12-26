import PaperIII.CharacterReduction
import PaperIII.AlgebraicTwistPromotion

-- Unconditional modularity | 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.


namespace PaperIII.RevisedModularity

-- MPVT, arXiv:2612.18507v1, Theorem A, specialization exclusions.
-- This is only the arithmetic part of the reflection reduction:
-- the motivic reflection/twist and CM inputs require their own proofs.
def mpvtExcluded (t : ℚ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 1/2 ∨ t = 4 ∨
  t = 1/4 ∨ t = 4/3 ∨ t = 3/4

theorem mpvt_reflection_obstruction (t : ℚ) :
    (mpvtExcluded t ∧ mpvtExcluded (1-t)) ↔
      t = 0 ∨ t = 1 ∨ t = 1/2 ∨ t = 1/4 ∨ t = 3/4 := by
  constructor
  · rintro ⟨ht, hr⟩
    unfold mpvtExcluded at ht hr
    rcases ht with h | h | h | h | h | h | h | h
    all_goals subst t <;> norm_num at hr <;> norm_num
  · intro h
    rcases h with h | h | h | h | h
    all_goals subst t <;> norm_num [mpvtExcluded]

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- The reflection does not remove the half. It must be supplied by
-- the CM argument. No assertion of automorphy is built into this lemma.
theorem reflection_reduction (M : ℚ → Prop)
    (ordinary : ∀ t, ¬mpvtExcluded t → M t)
    (reflect : ∀ t, t ≠ 0 → t ≠ 1 → M (1-t) → M t)
    (half : M (1/2)) (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hq : t ≠ 1/4) (h3 : t ≠ 3/4) : M t := by
  by_cases ht : mpvtExcluded t
  · apply reflect t h0 h1
    by_cases hr : mpvtExcluded (1-t)
    · rcases (mpvt_reflection_obstruction t).mp ⟨ht,hr⟩ with e|e|e|e|e
      · exact (h0 e).elim
      · exact (h1 e).elim
      · rw [e,show (1:ℚ)-1/2 = 1/2 by norm_num]
        exact half
      · exact (hq e).elim
      · exact (h3 e).elim
    · exact ordinary _ hr
  exact ordinary _ ht

theorem quarter_auxiliary_prime (N bound : ℕ) (hn : 0 < N) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ 5 ≤ p ∧ ¬ p ∣ N ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ ≠ p := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (N + bound + 5)
  have h : ¬ p ∣ N := fun d => (by have := Nat.le_of_dvd hn d; omega)
  exact ⟨p,prime,by omega,by omega,h,fun ℓ _ d e => h (e ▸ d)⟩

-- The two upper characters change by inverse primary twists.
theorem primary_pair_reduction {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (a z : Rˣ) (h : z^(p^n) = 1) :
    red ((a*z : Rˣ) : R) = red (a : R) ∧
    red (((a*z)⁻¹ : Rˣ) : R) = red ((a⁻¹ : Rˣ) : R) := by
  have hz : ∀ u : Rˣ, u^(p^n) = 1 → red (u : R) = 1 := by
    intro u hu
    apply primePowerRoot_eq_one p n
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  have hi : (z⁻¹)^(p^n) = 1 := by rw [inv_pow,h,inv_one]
  constructor
  · rw [Units.val_mul,map_mul,hz z h,mul_one]
  · rw [mul_inv_rev,Units.val_mul,map_mul,hz _ hi,one_mul]

end PaperIII.RevisedModularity
