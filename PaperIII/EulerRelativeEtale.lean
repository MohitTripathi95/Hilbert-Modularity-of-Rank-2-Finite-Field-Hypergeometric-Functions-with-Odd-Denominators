import PaperIII.ActualEulerGeneralDeck
import Mathlib.RingTheory.Etale.StandardEtale

/-! An actual relative branch-free Kummer chart for the unshifted Euler
family. R may be the parameter ring of the nonsingular base. This is
not yet the normalization across the four branch sections or a proper
curve. The finite etale base change is a chart-level result, not the
relative H^1 or lisse fibre theorem. -/
namespace PaperIII.EulerRelativeEtale
open Polynomial AlgebraicGeometry CategoryTheory
open scoped TensorProduct
noncomputable section
variable {R : Type*} [CommRing R]

def branchProduct (t : R) : R[X] := X*(1-X)*(1-C t*X)
abbrev Base (t : R) := Localization.Away (branchProduct t)

def radicand (N m : ℕ) (t : R) : R[X] :=
  X^m*(1-X)^(N-m)*(1-C t*X)^m

theorem radicand_unit (N m : ℕ) (t : R) :
    IsUnit (algebraMap R[X] (Base t) (radicand N m t)) := by
  let f := algebraMap R[X] (Base t)
  have hu : IsUnit (f (branchProduct t)) :=
    IsLocalization.Away.algebraMap_isUnit (branchProduct t)
  have hx : IsUnit (f X) := by
    apply isUnit_of_dvd_unit _ hu
    refine ⟨f ((1-X)*(1-C t*X)),?_⟩
    simp [branchProduct, map_mul, mul_assoc, f]
  have hy : IsUnit (f (1-X)) := by
    apply isUnit_of_dvd_unit _ hu
    refine ⟨f (X*(1-C t*X)),?_⟩
    simp [branchProduct, map_mul, f]
    <;> ring
  have hz : IsUnit (f (1-C t*X)) := by
    apply isUnit_of_dvd_unit _ hu
    refine ⟨f (X*(1-X)),?_⟩
    simp [branchProduct, map_mul, f]
    <;> ring
  change IsUnit (f (radicand N m t))
  simp only [radicand, map_mul, map_pow]
  exact ((hx.pow m).mul (hy.pow (N-m))).mul (hz.pow m)

def kummerPair (N : ℕ) (hN : N ≠ 0) (u v : Rˣ)
    (hu : (u : R) = (N : R)) : StandardEtalePair R where
  f := X^N-C (v : R)
  monic_f := monic_X_pow_sub_C _ hN
  g := 1
  cond := by
    refine ⟨C (↑u⁻¹ : R)*X*C (↑v⁻¹ : R), -C (↑v⁻¹ : R), 0,?_⟩
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero]
    have hdu : C (N:R)*C (↑u⁻¹ : R) = 1 := by
      rw [← C_mul, ← hu]
      simp
    have hv : C (v:R)*C (↑v⁻¹ : R) = 1 := by
      rw [← C_mul]
      simp
    have hp : (X : R[X])^(N-1)*X = X^N := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)]
    calc
      _ = (C (N:R)*C (↑u⁻¹ : R))*((X : R[X])^(N-1)*X)*C (↑v⁻¹ : R) -
          (X^N-C (v:R))*C (↑v⁻¹ : R) := by ring
      _ = C (v:R)*C (↑v⁻¹ : R) := by rw [hdu,hp,one_mul]; ring
      _ = 1 := hv

def eulerPair (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) : StandardEtalePair (Base t) :=
  kummerPair N hN hunit.unit (radicand_unit N m t).unit hunit.unit_spec

theorem eulerPair_equation (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) :
    (eulerPair N m t hN hunit).f =
      X^N-C (algebraMap R[X] (Base t) (radicand N m t)) := by
  change X^N-C (↑(radicand_unit N m t).unit : Base t) = _
  rw [(radicand_unit N m t).unit_spec]

abbrev EulerChart (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) := (eulerPair N m t hN hunit).Ring

theorem chart_etale (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) :
    Algebra.Etale (Base t) (EulerChart N m t hN hunit) := inferInstance

theorem chart_smooth (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) :
    Algebra.Smooth (Base t) (EulerChart N m t hN hunit) := inferInstance

theorem chart_base_change_etale (N m : ℕ) (t : R) (hN : N ≠ 0)
    (hunit : IsUnit (N : Base t)) (S : Type*) [CommRing S] [Algebra (Base t) S] :
    Algebra.Etale S (S ⊗[Base t] EulerChart N m t hN hunit) := inferInstance

end
end PaperIII.EulerRelativeEtale
