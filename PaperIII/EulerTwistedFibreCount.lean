import PaperIII.EulerFrobeniusFibres
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Count actual roots of the Kummer fibre polynomial fixed by the
specified twisted arithmetic Frobenius. This is the point-count side
of the twisted Lefschetz formula, not its cohomological assertion. -/
namespace PaperIII.EulerTwistedFibreCount
open Polynomial EulerFrobeniusFibres
noncomputable section
variable {F : Type*} [Field F] [Fintype F]
open scoped Classical

def fibrePolynomial (N : ℕ) (a : F) : F[X] := X^N-C a

abbrev Fibre (N : ℕ) (a : F) :=
  (fibrePolynomial N a).rootSet (AlgebraicClosure F)

theorem fibre_equation (N : ℕ) (a : F) (y : Fibre N a) :
    (y : AlgebraicClosure F)^N = algebraMap F (AlgebraicClosure F) a := by
  have h := (Polynomial.mem_rootSet.mp y.property).2
  change aeval (y : AlgebraicClosure F) (X^N-C a) = 0 at h
  rw [map_sub,map_pow,aeval_X,aeval_C] at h
  exact sub_eq_zero.mp h

theorem fibre_nonzero (N : ℕ) (a : F) (hn : N ≠ 0) (ha : a ≠ 0) (y : Fibre N a) :
    (y : AlgebraicClosure F) ≠ 0 := by
  intro hy
  have he := fibre_equation N a y
  rw [hy,zero_pow hn] at he
  exact ha ((algebraMap F (AlgebraicClosure F)).injective (he.symm.trans (map_zero _).symm))

theorem fibre_card (N : ℕ) (a : F) (hn : (N : F) ≠ 0) (ha : a ≠ 0) :
    Fintype.card (Fibre N a) = N := by
  have hs : (fibrePolynomial N a).Separable := Polynomial.separable_X_pow_sub_C a hn ha
  rw [Polynomial.card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  exact Polynomial.natDegree_X_pow_sub_C a

def twistedCount (N : ℕ) (a z : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y : Fibre N a =>
    (y : AlgebraicClosure F)^Fintype.card F =
      algebraMap F (AlgebraicClosure F) z*(y : AlgebraicClosure F))).card

theorem twisted_count (N d : ℕ) (a z : F)
    (hn : (N : F) ≠ 0) (ha : a ≠ 0)
    (hq : Fintype.card F-1 = N*d) :
    twistedCount N a z = if z = residueDeck d a then N else 0 := by
  classical
  have hn0 : N ≠ 0 := fun hz => hn (by simp [hz])
  unfold twistedCount
  have hiff (y : Fibre N a) :
      (y : AlgebraicClosure F)^Fintype.card F =
        algebraMap F (AlgebraicClosure F) z*(y : AlgebraicClosure F) ↔
      z = residueDeck d a :=
    twisted_fixed_iff N d a z (y : AlgebraicClosure F) hq (fibre_equation N a y) (fibre_nonzero N a hn0 ha y)
  simp_rw [hiff]
  by_cases hz : z = residueDeck d a
  · simp [hz,fibre_card N a hn ha]
  · simp [hz]

end
end PaperIII.EulerTwistedFibreCount
