import PaperIII.LevelFiveCartesianProjection
import PaperIII.LevelFiveBranchGeometry
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! Constant rank of the actual finite flat morphism, computed by the
Mathlib scheme rank function and the proved Cartesian chart squares.
The two chart rank computations are transported to every target point.
The genus-two curve and its structural properness and smoothness
are not asserted here. -/
namespace PaperIII.LevelFiveGlobalDegree

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveProjectiveBase LevelFiveChartRankTwo LevelFiveCartesianProjection
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] [CharZero K]

theorem chart_stalk_rank_two (p : K[X]) (x : PrimeSpectrum K[X]) :
    Module.rankAtStalk (R := K[X]) (ChartRing p) x = 2 := by
  letI : Module.Free K[X] (ChartRing p) := chart_module_free p
  have h := Module.rankAtStalk_eq_finrank_of_free (R := K[X]) (M := ChartRing p)
  rw [h]
  exact chart_module_finrank p

theorem chart_scheme_rank_two (p : K[X]) (x : affineLine K) :
    (chartProjection p).finrank x = 2 := by
  letI : Module.Free K[X] (ChartRing p) := chart_module_free p
  letI : Module.Flat K[X] (ChartRing p) := Module.Flat.of_free
  letI : Module.Finite K[X] (ChartRing p) := (equation_monic p).finite_adjoinRoot
  change (Spec.map (CommRingCat.ofHom (algebraMap K[X] (ChartRing p)))).finrank x = 2
  rw [Scheme.Hom.finrank_SpecMap_algebraMap]
  exact chart_stalk_rank_two p x

theorem chart_at_rank_two (t : K) (b : Bool) (x : affineLine K) :
    (chartProjectionAt t b).finrank x = 2 := by
  cases b
  · exact chart_scheme_rank_two (sextic t) x
  · exact chart_scheme_rank_two (infinitySextic t) x

theorem glued_projection_rank_two (t : K) (x : gluedLine K) :
    (gluedProjection t).finrank x = 2 := by
  letI : IsFinite (gluedProjection t) := glued_projection_finite t
  letI : Flat (gluedProjection t) := glued_projection_flat t
  obtain ⟨b,y,hy⟩ := base_chart_surjective x
  rw [← hy]
  rw [← Scheme.Hom.finrank_of_isPullback (chartInclusion t b) (chartProjectionAt t b)
    (gluedProjection t) (baseChartInclusion K b) (global_chart_pullback t b).flip y]
  exact chart_at_rank_two t b y

theorem glued_projection_rank_constant (t : K) :
    (gluedProjection t).finrank = 2 := by
  funext x
  exact glued_projection_rank_two t x

theorem glued_projection_surjective (t : K) : Surjective (gluedProjection t) := by
  letI : IsFinite (gluedProjection t) := glued_projection_finite t
  letI : Flat (gluedProjection t) := glued_projection_flat t
  apply (Scheme.Hom.one_le_finrank_iff_surjective (gluedProjection t)).mp
  intro x
  change 1 ≤ (gluedProjection t).finrank x
  rw [glued_projection_rank_two]
  decide

theorem actual_finite_flat_degree_two (t : K) :
    IsFinite (gluedProjection t) ∧ Flat (gluedProjection t) ∧
      (∀ x : gluedLine K, (gluedProjection t).finrank x = 2) :=
  ⟨glued_projection_finite t, glued_projection_flat t, glued_projection_rank_two t⟩

end
end PaperIII.LevelFiveGlobalDegree
