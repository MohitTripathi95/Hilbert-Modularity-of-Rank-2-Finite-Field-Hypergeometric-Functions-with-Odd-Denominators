import PaperIII.LevelFiveProjDiagramComparison

/-! Candidate global comparison by inverse open-cover gluing. -/
namespace PaperIII.LevelFiveGlobalProj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveProjectiveBase LevelFiveProjStandardCharts LevelFiveProjInverse
open LevelFiveProjDehomogenization LevelFiveProjOverlap LevelFiveProjLaurent
open LevelFiveProjChartComparison LevelFiveStructuralMap LevelFiveCartesianProjection
open LevelFiveGluedCurve LevelFiveProjDiagramComparison
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K]

theorem proj_charts_surjective (x : projectiveLine K) :
    ∃ (b : Bool) (y : projSpecAt K b), projInc K b y = x := by
  have hm : x ∈ (⨆ i : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X i)) := by
    rw [projective_chart_cover K]
    trivial
  have hu : x ∈ ⋃ i : Fin 2, (Proj.basicOpen (grade K) (MvPolynomial.X i) : Set (projectiveLine K)) := by
    simpa only [TopologicalSpace.Opens.coe_iSup] using hm
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
  have hr : x ∈ Set.range (standardChart K i) := by
    change x ∈ (standardChart K i).opensRange
    rw [standard_chart_range]
    exact hi
  obtain ⟨y,hy⟩ := hr
  fin_cases i
  · exact ⟨false,y,hy⟩
  · exact ⟨true,y,hy⟩

def projTwoCover : (projectiveLine K).OpenCover where
  I₀ := Bool
  X := projSpecAt K
  f := projInc K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨proj_charts_surjective K, ?_⟩
    intro b
    change IsOpenImmersion (standardChart K (chartIndex b))
    infer_instance

def projChartToGlued (b : Bool) : projSpecAt K b ⟶ gluedLine K :=
  (affineComparison K b).hom ≫ baseChartInclusion K b

theorem base_overlap_gluing :
    baseLeg K false ≫ baseChartInclusion K false =
      baseLeg K true ≫ baseChartInclusion K true := by
  exact (colimit.w (baseDiagram K) (WidePushoutShape.Hom.init false)).trans
    (colimit.w (baseDiagram K) (WidePushoutShape.Hom.init true)).symm

theorem proj_to_glued_compat_cross :
    pullback.fst (projInc K false) (projInc K true) ≫ projChartToGlued K false =
      pullback.snd (projInc K false) (projInc K true) ≫ projChartToGlued K true := by
  change pullback.fst (standardChart K 0) (standardChart K 1) ≫ _ =
    pullback.snd (standardChart K 0) (standardChart K 1) ≫ _
  rw [← projective_overlap_first K 0 1, ← projective_overlap_second K 0 1]
  change ((projectiveOverlapIso K 0 1).hom ≫ projLeg K false) ≫
    ((affineComparison K false).hom ≫ baseChartInclusion K false) =
    ((projectiveOverlapIso K 0 1).hom ≫ projLeg K true) ≫
    ((affineComparison K true).hom ≫ baseChartInclusion K true)
  simp only [Category.assoc]
  rw [← Category.assoc (projLeg K false), ← Category.assoc (projLeg K true),
    ← chart_leg_comparison K false, ← chart_leg_comparison K true]
  simp only [Category.assoc, base_overlap_gluing K]

theorem proj_to_glued_compat (b c : Bool) :
    pullback.fst (projInc K b) (projInc K c) ≫ projChartToGlued K b =
      pullback.snd (projInc K b) (projInc K c) ≫ projChartToGlued K c := by
  by_cases h : b = c
  · subst c
    letI : IsOpenImmersion (projInc K b) := by
      change IsOpenImmersion (standardChart K (chartIndex b))
      infer_instance
    have he : pullback.fst (projInc K b) (projInc K b) =
        pullback.snd (projInc K b) (projInc K b) :=
      (cancel_mono (projInc K b)).mp pullback.condition
    rw [he]
  · cases b <;> cases c
    · exact (h rfl).elim
    · exact proj_to_glued_compat_cross K
    · apply (cancel_epi (pullbackSymmetry (projInc K false) (projInc K true)).hom).mp
      rw [← Category.assoc, ← Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_snd]
      exact (proj_to_glued_compat_cross K).symm
    · exact (h rfl).elim

def projToGlued : projectiveLine K ⟶ gluedLine K :=
  (projTwoCover K).glueMorphisms (projChartToGlued K) (proj_to_glued_compat K)

theorem proj_to_glued_chart (b : Bool) :
    projInc K b ≫ projToGlued K = projChartToGlued K b :=
  (projTwoCover K).ι_glueMorphisms _ _ b

theorem glued_proj_hom_inv :
    gluedToProj K ≫ projToGlued K = 𝟙 _ := by
  apply (baseTwoCover (K := K)).hom_ext
  intro b
  change baseChartInclusion K b ≫ (gluedToProj K ≫ projToGlued K) =
    baseChartInclusion K b ≫ 𝟙 _
  rw [← Category.assoc, glued_to_proj_chart, affineToProj, Category.assoc,
    proj_to_glued_chart, projChartToGlued]
  simp

theorem glued_proj_inv_hom :
    projToGlued K ≫ gluedToProj K = 𝟙 _ := by
  apply (projTwoCover K).hom_ext
  intro b
  change projInc K b ≫ (projToGlued K ≫ gluedToProj K) = projInc K b ≫ 𝟙 _
  rw [← Category.assoc, proj_to_glued_chart, projChartToGlued, Category.assoc,
    glued_to_proj_chart, affineToProj]
  simp

def gluedProjIso : gluedLine K ≅ projectiveLine K where
  hom := gluedToProj K
  inv := projToGlued K
  hom_inv_id := glued_proj_hom_inv K
  inv_hom_id := glued_proj_inv_hom K


end
end PaperIII.LevelFiveGlobalProj
