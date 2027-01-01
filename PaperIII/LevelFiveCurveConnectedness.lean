import PaperIII.LevelFiveIntegralCharts
import PaperIII.LevelFiveStructuralMap
import Mathlib.AlgebraicGeometry.Properties

/-! Irreducibility and connectedness of the actual glued scheme over any
characteristic-zero field, once the integral charts are verified.
The common overlap is dense in both charts and hence in the entire curve.
This is not yet the identification of arbitrary scheme base changes. -/
namespace PaperIII.LevelFiveCurveConnectedness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveChartRankTwo LevelFiveCartesianProjection LevelFiveIntegralCharts
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] [CharZero K]

theorem chart_horizontal_ne_zero (p : K[X]) : horizontal p ≠ 0 := by
  have hdeg : 0 < (eqn p).degree := by
    rw [Polynomial.degree_eq_natDegree (equation_monic p).ne_zero, equation_degree]
    decide
  have hi : Function.Injective (AdjoinRoot.of (eqn p)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (equation_monic p) hdeg
  intro h
  change AdjoinRoot.of (eqn p) X = 0 at h
  exact X_ne_zero (hi (h.trans (map_zero _).symm))

theorem affine_overlap_domain (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    IsDomain (Overlap (sextic t)) := by
  letI : IsDomain (ChartRing (sextic t)) := sextic_chart_domain t ht ht1
  exact Localization.Away.isDomain (chart_horizontal_ne_zero (sextic t))

theorem chart_at_irreducible (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) (b : Bool) :
    IrreducibleSpace (chartAt t b) := by
  cases b
  · letI : IsDomain (ChartRing (sextic t)) := sextic_chart_domain t ht ht1
    change IrreducibleSpace (chartSpec (sextic t))
    infer_instance
  · letI : IsDomain (ChartRing (infinitySextic t)) := infinity_chart_domain t ht ht1
    change IrreducibleSpace (chartSpec (infinitySextic t))
    infer_instance

theorem overlap_image_dense (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) (b : Bool) :
    DenseRange (overlapToChart t b) := by
  letI : IsDomain (Overlap (sextic t)) := affine_overlap_domain t ht ht1
  letI : Nonempty (overlapSpec (sextic t)) := inferInstance
  letI : IrreducibleSpace (chartAt t b) := chart_at_irreducible t ht ht1 b
  exact (Scheme.Hom.isOpenEmbedding (overlapToChart t b)).isOpenMap.denseRange_of_isPreirreducibleSpace

theorem glued_curve_irreducible (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    IrreducibleSpace (gluedCurve t) := by
  letI : IsDomain (Overlap (sextic t)) := affine_overlap_domain t ht ht1
  letI : IrreducibleSpace (overlapSpec (sextic t)) := inferInstance
  let j := overlapToChart t false ≫ chartInclusion t false
  have hj : Dense (Set.range j) := by
    apply dense_iff_inter_open.mpr
    intro U hU hUn
    obtain ⟨x,hx⟩ := hUn
    obtain ⟨b,y,hy⟩ := curve_chart_surjective t x
    have hUn' : ((chartInclusion t b) ⁻¹' U : Set (chartAt t b)).Nonempty :=
      ⟨y, by change chartInclusion t b y ∈ U; rw [hy]; exact hx⟩
    have hU' : IsOpen ((chartInclusion t b) ⁻¹' U : Set (chartAt t b)) :=
      hU.preimage (chartInclusion t b).continuous
    have hd : Dense (Set.range (overlapToChart t b)) := overlap_image_dense t ht ht1 b
    obtain ⟨z, hz, v, hv⟩ := hd.inter_open_nonempty _ hU' hUn'
    refine ⟨chartInclusion t b z, hz, v, ?_⟩
    change j v = chartInclusion t b z
    dsimp only [j]
    rw [overlap_gluing_all t false b, Scheme.Hom.comp_apply, hv]
  have hI : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ j.continuous.continuousOn
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (gluedCurve t))
  rw [← hj.closure_eq]
  exact hI.closure

theorem glued_curve_connected (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    ConnectedSpace (gluedCurve t) := by
  letI : IrreducibleSpace (gluedCurve t) := glued_curve_irreducible t ht ht1
  infer_instance

end
end PaperIII.LevelFiveCurveConnectedness
