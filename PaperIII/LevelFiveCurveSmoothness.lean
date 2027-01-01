import PaperIII.LevelFiveStructuralMap
import PaperIII.LevelFiveSmoothCharts

/-! Source-local descent of smoothness on the actual structural map. -/
namespace PaperIII.LevelFiveCurveSmoothness
open AlgebraicGeometry CategoryTheory Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveProjectiveBase LevelFiveStructuralMap LevelFiveSmoothCharts
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [CharZero K]

theorem chart_structure_smooth (p : K[X]) (hp : p.Separable) :
    Smooth (chartProjection p ≫ affineStructure K) := by
  rw [chart_structure_algebraMap]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap K (ChartRing p)).Smooth
  exact RingHom.smooth_algebraMap.mpr (chart_algebra_smooth p hp)

theorem curve_structure_smooth (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Smooth (curveStructure t) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (curveTwoCover t)).mpr
  intro b
  change Bool at b
  change Smooth (chartInclusion t b ≫ curveStructure t)
  rw [curve_structure_chart]
  cases b
  · exact chart_structure_smooth _ (sextic_separable t ht ht1)
  · exact chart_structure_smooth _ (infinity_separable t ht ht1)

end
end PaperIII.LevelFiveCurveSmoothness
