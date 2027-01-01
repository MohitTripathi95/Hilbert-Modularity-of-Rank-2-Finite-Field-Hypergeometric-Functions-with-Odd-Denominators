import PaperIII.NearTermSchur
import PaperIII.LemmaTwists
import Mathlib.Algebra.Polynomial.Roots
/-! Finite-order algebraization of bounded-exponent scalar characters.
Local algebraicity, weight-zero implies bounded exponent, and global
class field theory are not assumed as proved. -/
namespace PaperIII.TrackDRankOne
open Polynomial
noncomputable section
variable {K G : Type*} [Field K] [Group G]

theorem bounded_exponent_finite_values (chi : G →* Kˣ)
    (n : ℕ) (hn : 0 < n) (h : chi^n = 1) :
    (Set.range (fun g => (chi g : K))).Finite := by
  have hp : (X^n - C (1:K) : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  apply (finite_setOfPred_isRoot hp).subset
  rintro x ⟨g,rfl⟩
  have hg : chi g ^ n = 1 := by
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using
      congrArg (fun f : G →* Kˣ => f g) h
  have hv : (chi g : K)^n = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Kˣ => (u : K)) hg
  change (X^n - C (1:K) : K[X]).eval (chi g : K) = 0
  simp [hv]

theorem product_finite_values (chi psi : G →* Kˣ)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hc : chi^n = 1) (hp : psi^m = 1) :
    (Set.range (fun g => ((chi*psi) g : K))).Finite := by
  obtain ⟨d,hd,he⟩ := LemmaTwists.finite_character_product chi psi n m hn hm hc hp
  exact bounded_exponent_finite_values _ d hd he

end
end PaperIII.TrackDRankOne
