import PaperIII.LevelFiveProjectiveBase

/-! The actual two affine chart algebras are finite free of rank two
over the coordinate polynomial ring. This is the affine rank calculation
for the global projection; the global Cartesian chart squares are still
needed before inferring that the glued map is finite locally free. -/
namespace PaperIII.LevelFiveChartRankTwo

open Polynomial
open LevelFiveChartOverlap
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem equation_monic (p : K[X]) : (eqn p).Monic :=
  monic_X_pow_sub_C _ (by decide)

theorem equation_degree (p : K[X]) : (eqn p).natDegree = 2 := by
  unfold eqn
  compute_degree!

def chartPowerBasis (p : K[X]) : PowerBasis K[X] (ChartRing p) :=
  AdjoinRoot.powerBasis' (equation_monic p)

theorem chartPowerBasis_dim (p : K[X]) : (chartPowerBasis p).dim = 2 := by
  change (eqn p).natDegree = 2
  exact equation_degree p

theorem chartPowerBasis_gen (p : K[X]) :
    (chartPowerBasis p).gen = AdjoinRoot.root (eqn p) := rfl

theorem chart_module_free (p : K[X]) : Module.Free K[X] (ChartRing p) :=
  (equation_monic p).free_adjoinRoot

theorem chart_module_finrank (p : K[X]) :
    Module.finrank K[X] (ChartRing p) = 2 := by
  rw [(chartPowerBasis p).finrank, chartPowerBasis_dim]

theorem both_chart_module_finrank (t : K) :
    Module.finrank K[X] (ChartRing (LevelFiveSexticGeometry.sextic t)) = 2 ∧
    Module.finrank K[X] (ChartRing (infinitySextic t)) = 2 :=
  ⟨chart_module_finrank _, chart_module_finrank _⟩

end
end PaperIII.LevelFiveChartRankTwo
