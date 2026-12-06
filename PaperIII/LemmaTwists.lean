import Mathlib
/-! Elementary character bookkeeping for lem:twistbookkeeping,
lem:quadratic-descent and related comparison lemmas. -/
namespace PaperIII.LemmaTwists
variable {G : Type*} [Group G] {K : Type*} [Field K]

theorem finite_character_product (chi psi : G →* Kˣ)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hc : chi^n = 1) (hp : psi^m = 1) :
    ∃ d : ℕ, 0 < d ∧ (chi*psi)^d = 1 := by
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  ext g
  have hcg : chi g ^ n = 1 := by simpa using congrArg (fun f : G →* Kˣ => f g) hc
  have hpg : psi g ^ m = 1 := by simpa using congrArg (fun f : G →* Kˣ => f g) hp
  change (chi g * psi g) ^ (n*m) = 1
  rw [mul_pow, pow_mul, hcg, one_pow, one_mul, Nat.mul_comm n m, pow_mul, hpg, one_pow]

theorem common_twist_ratio (a b c : Kˣ) : (c*a)/(c*b) = a/b := by
  apply Units.ext
  change (↑c : K) * ↑a / (↑c * ↑b) = ↑a / ↑b
  field_simp [Units.ne_zero c, Units.ne_zero b]

theorem character_involution (chi : G →* Kˣ) (g : G) (hg : g*g = 1) :
    chi g = 1 ∨ chi g = -1 := by
  have h : (chi g : K)^2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← map_mul, hg, map_one, Units.val_one]
  have hz : ((chi g : K)-1)*((chi g : K)+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h1
  · left; apply Units.ext; exact sub_eq_zero.mp h1
  · right; apply Units.ext; exact eq_neg_of_add_eq_zero_left h1
end PaperIII.LemmaTwists
