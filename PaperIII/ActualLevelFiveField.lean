import PaperIII.ParallelFiniteGroup
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Track A: the literal quotient field in proposition 82. The power
basis identifies every element with a pair of F3 coefficients. This is
the bridge from the previously audited enumeration to the actual field. -/
namespace PaperIII.ActualLevelFiveField
open Polynomial
noncomputable section

def quad : Polynomial (ZMod 3) := X^2+X+C 2

theorem quad_degree : quad.natDegree = 2 := by
  unfold quad
  compute_degree!

theorem quad_monic : quad.Monic := by
  change quad.leadingCoeff = 1
  rw [Polynomial.leadingCoeff,quad_degree]
  simp [quad,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]

theorem quad_irreducible : Irreducible quad := by
  apply (quad_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [quad_degree]) (by rw [quad_degree]; decide)).2
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have hr := (Polynomial.mem_roots quad_monic.ne_zero).mp hx
  exact ParallelFiniteGroup.quadratic_no_root x (by simpa [quad,Polynomial.IsRoot] using hr)

abbrev K := AdjoinRoot quad
instance : Fact (Irreducible quad) := ⟨quad_irreducible⟩

def alpha : K := AdjoinRoot.root quad

def basis : Module.Basis (Fin 2) (ZMod 3) K :=
  (AdjoinRoot.powerBasis' quad_monic).basis.reindex (finCongr quad_degree)

theorem basis_zero : basis 0 = 1 := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  change AdjoinRoot.root quad ^ (0 : ℕ) = 1
  simp

theorem basis_one : basis 1 = alpha := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  change AdjoinRoot.root quad ^ (1 : ℕ) = alpha
  simp [alpha]

theorem root_relation : alpha^2 = 1+2*alpha := by
  have hr : alpha^2 + alpha + (2:K) = 0 := by
    calc
      _ = (X^2+X+C 2 : Polynomial (ZMod 3)).eval₂ (AdjoinRoot.of quad) alpha := by
        simp only [eval₂_add,eval₂_pow,eval₂_X]
        have hc : (2 : Polynomial (ZMod 3)) = C (2 : ZMod 3) := (map_ofNat C 2).symm
        rw [hc,eval₂_C,map_ofNat]
      _ = 0 := AdjoinRoot.eval₂_root quad
  have h3 : (3:K) = 0 := by
    have hh : (3 : ZMod 3) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of quad) hh
  linear_combination hr- h3*(alpha+1)

theorem actual_field_card : Nat.card K = 9 := by
  rw [Nat.card_congr basis.equivFun.toEquiv]
  simp

def decode (n : ℕ) : K :=
  algebraMap (ZMod 3) K (n%3 : ℕ) +
  algebraMap (ZMod 3) K (n/3 : ℕ)*alpha

theorem coefficient_codes : ∀ a b : ZMod 3, ∃ n : Fin 9,
    ((n.val%3 : ℕ):ZMod 3) = a ∧ ((n.val/3 : ℕ):ZMod 3) = b := by decide

theorem decode_surjective (x : K) : ∃ n : Fin 9, decode n.val = x := by
  obtain ⟨n,h0,h1⟩ := coefficient_codes (basis.repr x 0) (basis.repr x 1)
  refine ⟨n,?_⟩
  unfold decode
  rw [h0,h1]
  have hs := basis.sum_repr x
  simpa only [Fin.sum_univ_two,Algebra.smul_def,basis_zero,basis_one,mul_one] using hs

theorem coefficients_of_decode (n : ℕ) :
    basis.repr (decode n) 0 = ((n%3 : ℕ):ZMod 3) ∧
      basis.repr (decode n) 1 = ((n/3 : ℕ):ZMod 3) := by
  have h : decode n =
      ((n%3 : ℕ):ZMod 3) • basis 0 + ((n/3 : ℕ):ZMod 3) • basis 1 := by
    simp [decode,basis_zero,basis_one,Algebra.smul_def]
  rw [h]
  simp

theorem code_injective : Function.Injective (fun n : Fin 9 => decode n.val) := by
  intro n m h
  have h0 := congrArg (fun x : K => basis.repr x 0) h
  have h1 := congrArg (fun x : K => basis.repr x 1) h
  rw [(coefficients_of_decode _).1,(coefficients_of_decode _).1] at h0
  rw [(coefficients_of_decode _).2,(coefficients_of_decode _).2] at h1
  have hh : ∀ n m : Fin 9,
      ((n.val%3 : ℕ):ZMod 3) = ((m.val%3 : ℕ):ZMod 3) →
      ((n.val/3 : ℕ):ZMod 3) = ((m.val/3 : ℕ):ZMod 3) → n = m := by decide
  exact hh n m h0 h1

def codeEquiv : Fin 9 ≃ K :=
  Equiv.ofBijective (fun n => decode n.val) ⟨code_injective,decode_surjective⟩

end
end PaperIII.ActualLevelFiveField
