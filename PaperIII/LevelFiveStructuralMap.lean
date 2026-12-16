import PaperIII.LevelFiveGlobalDegree
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Actual structural maps to Spec K and compatibility with the charts.
The base properness implication is explicitly conditional; no Proj
comparison or structural properness certificate is asserted. -/
namespace PaperIII.LevelFiveStructuralMap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveProjectiveBase LevelFiveCartesianProjection LevelFiveGlobalDegree
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) [Field K] [CharZero K]

def affineStructure : affineLine K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

def puncturedStructure : puncturedLine K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Laurent K)))

theorem base_open_structure : baseOpen K ≫ affineStructure K = puncturedStructure K := by
  unfold baseOpen affineStructure puncturedStructure
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (IsScalarTower.algebraMap_apply K K[X] (Laurent K) x).symm

theorem base_transition_structure :
    (baseTransition K).hom ≫ puncturedStructure K = puncturedStructure K := by
  change Spec.map (CommRingCat.ofHom (baseInversion K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Laurent K))) =
    Spec.map (CommRingCat.ofHom (algebraMap K (Laurent K)))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (baseInversion K).commutes x

theorem base_leg_structure (b : Bool) :
    baseLeg K b ≫ affineStructure K = puncturedStructure K := by
  cases b
  · exact base_open_structure K
  · change ((baseTransition K).hom ≫ baseOpen K) ≫ affineStructure K = puncturedStructure K
    rw [Category.assoc, base_open_structure, base_transition_structure]

def baseStructureCocone : Cocone (baseDiagram K) where
  pt := Spec (CommRingCat.of K)
  ι :=
    { app := fun i => match i with
        | none => puncturedStructure K
        | some _ => affineStructure K
      naturality := by
        intro i j f
        change WidePushoutShape.Hom i j at f
        cases f with
        | id => simp
        | init b =>
          change baseLeg K b ≫ affineStructure K = puncturedStructure K ≫ 𝟙 _
          rw [Category.comp_id, base_leg_structure] }

def baseStructure : gluedLine K ⟶ Spec (CommRingCat.of K) :=
  colimit.desc (baseDiagram K) (baseStructureCocone K)

theorem base_structure_chart (b : Bool) :
    baseChartInclusion K b ≫ baseStructure K = affineStructure K := by
  exact colimit.ι_desc (baseStructureCocone K) (some b)

variable {K}

def curveStructure (t : K) : gluedCurve t ⟶ Spec (CommRingCat.of K) :=
  gluedProjection t ≫ baseStructure K

theorem curve_structure_chart (t : K) (b : Bool) :
    chartInclusion t b ≫ curveStructure t = chartProjectionAt t b ≫ affineStructure K := by
  rw [curveStructure, ← Category.assoc, glued_projection_chart, Category.assoc,
    base_structure_chart]

theorem chart_structure_algebraMap (p : K[X]) :
    chartProjection p ≫ affineStructure K =
      Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing p))) := by
  unfold chartProjection affineStructure
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (IsScalarTower.algebraMap_apply K K[X] (ChartRing p) x).symm

def curveTwoCover (t : K) : (gluedCurve t).OpenCover where
  I₀ := Bool
  X := chartAt t
  f := chartInclusion t
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨curve_chart_surjective t, fun b => chartInclusion_open t b⟩

theorem affine_structure_smooth : Smooth (affineStructure K) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K K[X])))
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap K K[X]).Smooth
  apply RingHom.smooth_algebraMap.mpr
  exact ⟨Algebra.FormallySmooth.polynomial K, inferInstance⟩

theorem base_structure_smooth : Smooth (baseStructure K) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (baseTwoCover (K := K))).mpr
  intro b
  change Bool at b
  change Smooth (baseChartInclusion K b ≫ baseStructure K)
  rw [base_structure_chart]
  exact affine_structure_smooth

theorem curve_structure_proper_of_base (t : K) (h : IsProper (baseStructure K)) :
    IsProper (curveStructure t) := by
  letI : IsProper (baseStructure K) := h
  letI : IsProper (gluedProjection t) := glued_projection_proper t
  change IsProper (gluedProjection t ≫ baseStructure K)
  infer_instance

end
end PaperIII.LevelFiveStructuralMap
