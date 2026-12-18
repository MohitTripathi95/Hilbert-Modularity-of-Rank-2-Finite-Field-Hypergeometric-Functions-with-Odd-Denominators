import PaperIII.LevelFiveGlobalProj

/-! Candidate comparison preserving structural maps, hence properness. -/
namespace PaperIII.LevelFiveAbsoluteProperness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveProjectiveBase LevelFiveProjStandardCharts LevelFiveProjChartComparison
open LevelFiveStructuralMap LevelFiveCartesianProjection LevelFiveGluedCurve
open LevelFiveProjDiagramComparison LevelFiveGlobalProj
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K]

theorem affine_to_proj_structure (b : Bool) :
    affineToProj K b ≫ projStructure K = affineStructure K := by
  cases b
  · change ((chartAffineIso K 0 1 (by decide)).inv ≫ standardChart K 0) ≫
      projStructure K = affineStructure K
    rw [Category.assoc, standard_chart_structure K 0 1 (by decide)]
    simp
  · change ((chartAffineIso K 1 0 (by decide)).inv ≫ standardChart K 1) ≫
      projStructure K = affineStructure K
    rw [Category.assoc, standard_chart_structure K 1 0 (by decide)]
    simp

theorem glued_to_proj_structure :
    gluedToProj K ≫ projStructure K = baseStructure K := by
  apply (baseTwoCover (K := K)).hom_ext
  intro b
  change baseChartInclusion K b ≫ (gluedToProj K ≫ projStructure K) =
    baseChartInclusion K b ≫ baseStructure K
  rw [← Category.assoc, glued_to_proj_chart, affine_to_proj_structure, base_structure_chart]

theorem actual_base_proper : IsProper (baseStructure K) := by
  rw [← glued_to_proj_structure K]
  letI : IsIso (gluedToProj K) := (gluedProjIso K).isIso_hom
  letI : IsProper (projStructure K) := proj_structure_proper K
  infer_instance

theorem actual_curve_proper (t : K) : IsProper (curveStructure t) :=
  curve_structure_proper_of_base t (actual_base_proper K)

end
end PaperIII.LevelFiveAbsoluteProperness
