import PaperIII.LevelFiveChartRankTwo

/-! The actual affine curve chart has the even/odd polynomial
coordinates 1 and the adjoined ordinate. This identifies the
coefficients of the chart image in the actual localized ring. -/
namespace PaperIII.LevelFiveChartCoordinates
open Polynomial LevelFiveChartOverlap LevelFiveChartRankTwo
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000

def chartBasis (p : K[X]) : Module.Basis (Fin 2) K[X] (ChartRing p) :=
  (chartPowerBasis p).basis.reindex (finCongr (chartPowerBasis_dim p))

theorem chartBasis_zero (p : K[X]) : chartBasis p 0 = 1 := by
  rw [chartBasis, Module.Basis.reindex_apply, (chartPowerBasis p).basis_eq_pow]
  change (chartPowerBasis p).gen ^ 0 = 1
  exact pow_zero _

theorem chartBasis_one (p : K[X]) : chartBasis p 1 = AdjoinRoot.root (eqn p) := by
  rw [chartBasis, Module.Basis.reindex_apply, (chartPowerBasis p).basis_eq_pow]
  change (chartPowerBasis p).gen ^ 1 = AdjoinRoot.root (eqn p)
  rw [pow_one, chartPowerBasis_gen]

def chartCoordinates (p : K[X]) : ChartRing p ≃ₗ[K[X]] (Fin 2 → K[X]) :=
  (chartBasis p).equivFun

theorem chart_coordinates_reconstruct (p : K[X]) (z : ChartRing p) :
    AdjoinRoot.of (eqn p) (chartCoordinates p z 0) +
      AdjoinRoot.of (eqn p) (chartCoordinates p z 1) * AdjoinRoot.root (eqn p) = z := by
  have h := (chartBasis p).sum_repr z
  rw [Fin.sum_univ_two, chartBasis_zero, chartBasis_one] at h
  change algebraMap K[X] (ChartRing p) (chartCoordinates p z 0) +
    algebraMap K[X] (ChartRing p) (chartCoordinates p z 1) * AdjoinRoot.root (eqn p) = z
  simpa only [chartCoordinates, Module.Basis.equivFun_apply, Algebra.smul_def, mul_one] using h

theorem chart_image_coordinates (p : K[X]) (z : ChartRing p) :
    algebraMap (ChartRing p) (Overlap p) z =
      aeval (coord p) (chartCoordinates p z 0) +
        aeval (coord p) (chartCoordinates p z 1) * ordinate p := by
  have h := congrArg (algebraMap (ChartRing p) (Overlap p)) (chart_coordinates_reconstruct p z)
  rw [map_add, map_mul, polynomial_map, polynomial_map] at h
  exact h.symm

end
end PaperIII.LevelFiveChartCoordinates
