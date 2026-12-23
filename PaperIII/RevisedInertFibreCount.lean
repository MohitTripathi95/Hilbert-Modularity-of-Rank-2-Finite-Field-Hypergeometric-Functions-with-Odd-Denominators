import PaperIII.EulerTwistedFibreCount
import PaperIII.EulerWeightedTrace

/-! Proposition 5.1: the plus-one exponent at an inert prime, rather
than the split-prime exponent q-1. Count the actual roots of y^N=a.
The identification of the geometric fixed points and the Lefschetz
cohomology formula is not asserted here. -/
namespace PaperIII.RevisedInertFibreCount
open Polynomial EulerTwistedFibreCount
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

-- Provide the decision procedure at statement elaboration, not only in the proof.
local instance : DecidableEq F := Classical.decEq F

theorem inert_fibre_power (N Q d : ℕ) (a : F) (hQ : Q+1 = N*d)
    (y : Fibre N a) :
    (y : AlgebraicClosure F)^(Q+1) = algebraMap F (AlgebraicClosure F) (a^d) := by
  rw [hQ,pow_mul,fibre_equation,map_pow]

theorem inert_fibre_fixed_iff (N Q d : ℕ) (a z : F) (hQ : Q+1 = N*d)
    (y : Fibre N a) :
    (y : AlgebraicClosure F)^(Q+1) = algebraMap F (AlgebraicClosure F) z ↔
      z = a^d := by
  rw [inert_fibre_power N Q d a hQ y]
  exact ⟨fun h => ((algebraMap F (AlgebraicClosure F)).injective h).symm,
    fun h => by rw [h]⟩

def inertCount (N Q : ℕ) (a z : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y : Fibre N a =>
    (y : AlgebraicClosure F)^(Q+1) = algebraMap F (AlgebraicClosure F) z)).card

theorem inert_count (N Q d : ℕ) (a z : F) (hn : (N : F) ≠ 0)
    (ha : a ≠ 0) (hQ : Q+1 = N*d) :
    inertCount N Q a z = if z = a^d then N else 0 := by
  classical
  unfold inertCount
  simp_rw [inert_fibre_fixed_iff N Q d a z hQ]
  by_cases hz : z = a^d
  · simp [hz,fibre_card N a hn ha]
  · simp [hz]

/-- The character-weighted point contribution of an individual norm
fibre: all N lifts contribute at exactly one deck value. -/
theorem inert_weighted_fibre {L : Type*} [Field L]
    (N Q d : ℕ) (a : F) (hn : (N : F) ≠ 0) (ha : a ≠ 0)
    (hQ : Q+1 = N*d) (S : Finset F) (hS : a^d ∈ S) (w : F → L) :
    ∑ z ∈ S, w z * (inertCount N Q a z : L) = w (a^d) * (N : L) := by
  classical
  rw [Finset.sum_eq_single (a^d)]
  · rw [inert_count N Q d a (a^d) hn ha hQ,if_pos rfl]
  · intro z _ hne
    rw [inert_count N Q d a z hn ha hQ,if_neg hne,Nat.cast_zero,mul_zero]
  · intro hnmem
    exact (hnmem hS).elim

/-- The norm equation identifies the Q-power with the inversion on the
horizontal coordinate. -/
theorem norm_fibre_frobenius (Q : ℕ) (t x : F) (ht : t ≠ 0)
    (hx : x^(Q+1) = t⁻¹) :
    x^Q = (t*x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : Q+1 ≠ 0)] at hx
    exact (inv_ne_zero ht) hx.symm
  rw [pow_succ] at hx
  apply mul_right_cancel₀ hx0
  rw [hx,mul_inv, mul_assoc,inv_mul_cancel₀ hx0,mul_one]

theorem norm_fibre_ratio_frobenius (Q : ℕ) (t x : F) (ht : t ≠ 0)
    (ht1 : t ≠ 1) (htQ : t^Q = t) (hx : x^(Q+1) = t⁻¹) :
    GPRVInversionChart.eulerRatio t (x^Q) =
      (GPRVInversionChart.eulerRatio t x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : Q+1 ≠ 0)] at hx
    exact (inv_ne_zero ht) hx.symm
  have h1 : 1-x ≠ 0 := by
    intro h
    have he : x = 1 := (sub_eq_zero.mp h).symm
    rw [he,one_pow] at hx
    exact ht1 (by simpa using congrArg Inv.inv hx.symm)
  have h2 : 1-t*x ≠ 0 := by
    intro h
    have he : t*x = 1 := (sub_eq_zero.mp h).symm
    have hxQ : x^Q = 1 := by rw [norm_fibre_frobenius Q t x ht hx,he,inv_one]
    have hp := congrArg (fun a : F => a^Q) he
    change (t*x)^Q = 1^Q at hp
    rw [mul_pow,htQ,hxQ,mul_one,one_pow] at hp
    exact ht1 hp
  rw [norm_fibre_frobenius Q t x ht hx]
  exact GPRVInversionChart.ratio_inversion t x ht hx0 h1 h2

end
end PaperIII.RevisedInertFibreCount
