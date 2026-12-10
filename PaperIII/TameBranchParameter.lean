import PaperIII.EulerRelativeEtale
import Mathlib.Data.Int.GCD

/-! Split tame local branch model y^N=x^m after extracting the root of
the local unit. The polynomial parameter chart is an actual affine
scheme, with its map to the singular Kummer chart. Bezout recovers the
parameter on the punctured chart. Gluing and descent of the unit
trivializations to the relative Euler curve remain to be proved. -/
namespace PaperIII.TameBranchParameter
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {R : Type*} [CommRing R]

def branchEquation (N m : ℕ) : (R[X])[X] := X^N-C (X^m)
abbrev BranchRing (N m : ℕ) := AdjoinRoot (branchEquation (R := R) N m)

def baseMap (N : ℕ) : R[X] →+* R[X] := eval₂RingHom C (X^N)

@[simp] theorem baseMap_X (N : ℕ) : baseMap (R := R) N X = X^N := by
  simp [baseMap]

theorem branchRelation (N m : ℕ) :
    (branchEquation (R := R) N m).eval₂ (baseMap N) (X^m : R[X]) = 0 := by
  rw [branchEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_pow, baseMap_X,
    ← pow_mul, ← pow_mul, Nat.mul_comm m N, sub_self]

def branchMap (N m : ℕ) : BranchRing (R := R) N m →+* R[X] :=
  AdjoinRoot.lift (baseMap N) (X^m) (branchRelation (R := R) N m)

theorem branchMap_base (N m : ℕ) :
    branchMap (R := R) N m (AdjoinRoot.of (branchEquation N m) X) = X^N := by
  rw [branchMap, AdjoinRoot.lift_of, baseMap_X]

theorem branchMap_root (N m : ℕ) :
    branchMap (R := R) N m (AdjoinRoot.root (branchEquation N m)) = X^m :=
  AdjoinRoot.lift_root (branchRelation (R := R) N m)

def parameterScheme : Scheme := Spec (CommRingCat.of R[X])

def branchScheme (N m : ℕ) : Scheme :=
  Spec (CommRingCat.of (BranchRing (R := R) N m))

def parameterMap (N m : ℕ) :
    parameterScheme (R := R) ⟶ branchScheme (R := R) N m :=
  Spec.map (CommRingCat.ofHom (branchMap (R := R) N m))

/-- On the split punctured chart, the two coordinate powers
recover the parameter with the actual Bezout coefficients. -/
theorem parameter_recovery {G : Type*} [CommGroup G]
    (N m : ℕ) (h : N.Coprime m) (s : G) :
    (s^N)^(Nat.gcdA N m)*(s^m)^(Nat.gcdB N m) = s := by
  have hb := Nat.gcd_eq_gcd_ab N m
  rw [show Nat.gcd N m = 1 from h] at hb
  calc
    _ = s^((N:ℤ)*Nat.gcdA N m) * s^((m:ℤ)*Nat.gcdB N m) := by
      rw [zpow_mul, zpow_mul]
      simp
    _ = s^((N:ℤ)*Nat.gcdA N m+(m:ℤ)*Nat.gcdB N m) := by rw [zpow_add]
    _ = s := by rw [← hb]; simp

/-- The base coordinate is integral in the parameter chart in the
literal sense that its defining equation is monic of degree N. -/
theorem parameter_monic_relation (N : ℕ) (hN : N ≠ 0) :
    (X^N-C (X^N : R[X]) : (R[X])[X]).Monic ∧
      (X^N-C (X^N : R[X]) : (R[X])[X]).eval X = 0 := by
  exact ⟨monic_X_pow_sub_C _ hN, by simp⟩

end
end PaperIII.TameBranchParameter
