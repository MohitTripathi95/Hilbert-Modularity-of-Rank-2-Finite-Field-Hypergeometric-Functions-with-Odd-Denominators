import PaperIII.LevelFiveChartCoordinates
import PaperIII.LevelFiveLaurentGenus
import Mathlib.RingTheory.Localization.Module

/-! Localize the actual affine chart basis at the horizontal coordinate.
The base localization is Mathlib's genuine Laurent polynomial ring.
This is the coefficient decomposition of the actual overlap, rather
than a separately postulated quadratic Laurent algebra. -/
namespace PaperIII.LevelFiveLocalizedBasis
open Polynomial LaurentPolynomial LevelFiveChartOverlap LevelFiveChartCoordinates
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

instance overlap_localizes_base (p : K[X]) :
    IsLocalization (Algebra.algebraMapSubmonoid (ChartRing p)
      (Submonoid.powers (X : K[X]))) (Overlap p) := by
  change IsLocalization ((Submonoid.powers (X : K[X])).map
    (algebraMap K[X] (ChartRing p)).toMonoidHom) (Overlap p)
  rw [Submonoid.map_powers]
  exact inferInstanceAs (IsLocalization.Away (horizontal p) (Overlap p))

noncomputable instance (priority := 2000) overlapLaurentAlgebra (p : K[X]) :
    Algebra (LaurentPolynomial K) (Overlap p) :=
  localizationAlgebra (Rₘ := LaurentPolynomial K) (Sₘ := Overlap p)
    (Submonoid.powers (X : K[X])) (ChartRing p)

-- Expose the scalar action directly to avoid expensive generic searches through localization instances.
instance (priority := 2000) overlapLaurentSMul (p : K[X]) :
    SMul (LaurentPolynomial K) (Overlap p) :=
  (overlapLaurentAlgebra p).toSMul

-- Elaborate the canonical self action before the Laurent module, and keep
-- the generic algebra-to-module construction away from the reducible chart.
set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfModule (p : K[X]) :
    Module (ChartRing p) (ChartRing p) := Semiring.toModule

set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfDistribMulAction (p : K[X]) :
    DistribMulAction (ChartRing p) (ChartRing p) :=
  (chartRingSelfModule p).toDistribMulAction

private def canonicalAlgebraModule {R S : Type*} [CommSemiring R] [Semiring S]
    (a : Algebra R S) : Module R S :=
  @Algebra.toModule R S _ _ a

set_option backward.isDefEq.respectTransparency true in
instance (priority := 2000) overlapLaurentModule (p : K[X]) :
    Module (LaurentPolynomial K) (Overlap p) :=
  canonicalAlgebraModule (overlapLaurentAlgebra p)

instance overlapPolynomialTower (p : K[X]) :
    IsScalarTower K[X] (LaurentPolynomial K) (Overlap p) :=
  isScalarTower_localizationAlgebra (Rₘ := LaurentPolynomial K) (Sₘ := Overlap p)
    (Submonoid.powers (X : K[X])) (ChartRing p)

instance overlapConstantTower (p : K[X]) :
    IsScalarTower K (LaurentPolynomial K) (Overlap p) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [← LaurentPolynomial.C_eq_algebraMap, ← Polynomial.toLaurent_C,
    ← LaurentPolynomial.algebraMap_eq_toLaurent,
    ← IsScalarTower.algebraMap_apply K[X] (LaurentPolynomial K) (Overlap p)]
  exact IsScalarTower.algebraMap_apply K K[X] (Overlap p) a

def overlapBasis (p : K[X]) :
    Module.Basis (Fin 2) (LaurentPolynomial K) (Overlap p) :=
  (chartBasis p).localizationLocalization (LaurentPolynomial K)
    (Submonoid.powers (X : K[X])) (Overlap p)

theorem overlapBasis_zero (p : K[X]) : overlapBasis p 0 = 1 := by
  rw [overlapBasis, Module.Basis.localizationLocalization_apply, chartBasis_zero, map_one]

theorem overlapBasis_one (p : K[X]) : overlapBasis p 1 = ordinate p := by
  rw [overlapBasis, Module.Basis.localizationLocalization_apply, chartBasis_one]
  rfl

def overlapCoordinates (p : K[X]) :
    Overlap p ≃ₗ[LaurentPolynomial K] (Fin 2 → LaurentPolynomial K) :=
  (overlapBasis p).equivFun

def overlapCoordinatesK (p : K[X]) :
    Overlap p ≃ₗ[K] (Fin 2 → LaurentPolynomial K) :=
  (overlapCoordinates p).restrictScalars K

theorem overlap_coordinates_localization (p : K[X]) (z : ChartRing p) (i : Fin 2) :
    overlapCoordinates p (algebraMap (ChartRing p) (Overlap p) z) i =
      (chartCoordinates p z i).toLaurent := by
  simp only [overlapCoordinates, chartCoordinates, Module.Basis.equivFun_apply,
    overlapBasis, Module.Basis.localizationLocalization_repr_algebraMap,
    LaurentPolynomial.algebraMap_eq_toLaurent]

theorem overlap_coordinates_reconstruct (p : K[X]) (z : Overlap p) :
    algebraMap (LaurentPolynomial K) (Overlap p) (overlapCoordinates p z 0) +
      algebraMap (LaurentPolynomial K) (Overlap p) (overlapCoordinates p z 1) *
        ordinate p = z := by
  have h := (overlapBasis p).sum_repr z
  rw [Fin.sum_univ_two, overlapBasis_zero, overlapBasis_one] at h
  simpa only [overlapCoordinates, Module.Basis.equivFun_apply,
    Algebra.smul_def, mul_one] using h

theorem overlap_coordinates_inverse (p : K[X]) (v : Fin 2 → LaurentPolynomial K) :
    (overlapCoordinates p).symm v =
      algebraMap (LaurentPolynomial K) (Overlap p) (v 0) +
      algebraMap (LaurentPolynomial K) (Overlap p) (v 1) * ordinate p := by
  have h := overlap_coordinates_reconstruct p ((overlapCoordinates p).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem laurent_coord (p : K[X]) :
    algebraMap (LaurentPolynomial K) (Overlap p) (T 1) = coord p := by
  rw [← Polynomial.toLaurent_X, ← LaurentPolynomial.algebraMap_eq_toLaurent,
    ← IsScalarTower.algebraMap_apply K[X] (LaurentPolynomial K) (Overlap p)]
  rfl

theorem laurent_inv_coord (p : K[X]) :
    algebraMap (LaurentPolynomial K) (Overlap p) (T (-1)) = invCoord p := by
  have h : (T 1 : LaurentPolynomial K) * T (-1) = 1 := by
    rw [← T_add, show (1 : ℤ) + (-1) = 0 by decide, T_zero]
  have he := congrArg (algebraMap (LaurentPolynomial K) (Overlap p)) h
  rw [map_mul, map_one, laurent_coord] at he
  calc
    _ = (invCoord p * coord p) *
        algebraMap (LaurentPolynomial K) (Overlap p) (T (-1)) := by
      rw [mul_comm (invCoord p) (coord p), coord_inv, one_mul]
    _ = _ := by rw [mul_assoc, he, mul_one]

theorem laurent_inv_cube (p : K[X]) :
    algebraMap (LaurentPolynomial K) (Overlap p) (T (-3)) = invCoord p ^ 3 := by
  have he : (T (-1) : LaurentPolynomial K) ^ 3 = T (-3) := by
    rw [T_pow] <;> norm_num
  rw [← he, map_pow, laurent_inv_coord]

end
end PaperIII.LevelFiveLocalizedBasis
