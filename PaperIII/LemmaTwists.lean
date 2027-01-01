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
  apply MonoidHom.ext
  intro g
  have hc' : chi g ^ n = 1 := by
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using
      congrArg (fun f : G →* Kˣ => f g) hc
  have hp' : psi g ^ m = 1 := by
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using
      congrArg (fun f : G →* Kˣ => f g) hp
  simp only [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.one_apply]
  calc
    (chi g * psi g) ^ (n*m) = chi g ^ (n*m) * psi g ^ (n*m) := mul_pow _ _ _
    _ = 1 := by
      have h₁ : chi g ^ (n*m) = 1 := by rw [pow_mul, hc', one_pow]
      have h₂ : psi g ^ (n*m) = 1 := by rw [Nat.mul_comm n m, pow_mul, hp', one_pow]
      rw [h₁, h₂, one_mul]

theorem common_twist_ratio (a b c : Kˣ) : (c*a)/(c*b) = a/b := by
  calc
    (c*a)/(c*b) = (c/c)*(a/b) := by rw [mul_div_mul_comm]
    _ = a/b := by simp

theorem character_involution (chi : G →* Kˣ) (g : G) (hg : g*g = 1) :
    chi g = 1 ∨ chi g = -1 := by
  have h : (chi g : K)^2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← map_mul, hg, map_one, Units.val_one]
  have hz : ((chi g : K)-1)*((chi g : K)+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h1
  · left; apply Units.ext; exact sub_eq_zero.mp h1
  · right; apply Units.ext; exact eq_neg_of_add_eq_zero_left h1
end PaperIII.LemmaTwists
