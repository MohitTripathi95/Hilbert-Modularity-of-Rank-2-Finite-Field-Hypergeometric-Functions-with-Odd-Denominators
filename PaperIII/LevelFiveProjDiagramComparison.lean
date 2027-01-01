import PaperIII.LevelFiveProjLaurent
import PaperIII.LevelFiveProjChartComparison
import PaperIII.LevelFiveCartesianProjection

/-! Candidate construction of the actual isomorphism between the glued
two-chart base and Proj, using both verified Laurent transition maps.
The proof compares the actual scheme diagrams and structural maps. -/
namespace PaperIII.LevelFiveProjDiagramComparison
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveProjectiveBase LevelFiveProjStandardCharts LevelFiveProjInverse
open LevelFiveProjDehomogenization LevelFiveProjOverlap LevelFiveProjLaurent
open LevelFiveProjChartComparison LevelFiveStructuralMap LevelFiveCartesianProjection
open LevelFiveGluedCurve
noncomputable section
universe u
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K]

def chartIndex : Bool → Fin 2
  | false => 0
  | true => 1

def projSpecAt (b : Bool) : Scheme.{u} :=
  Spec (CommRingCat.of (AwayChart K (chartIndex b)))

def projInc (b : Bool) : projSpecAt K b ⟶ projectiveLine K :=
  standardChart K (chartIndex b)

def affineComparison (b : Bool) : projSpecAt K b ≅ affineLine K :=
  match b with
  | false => chartAffineIso K 0 1 (by decide)
  | true => chartAffineIso K 1 0 (by decide)

def overlapComparison : productChartSpec K 0 1 ≅ puncturedLine K where
  hom := Spec.map (CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).symm.toRingHom ≫
        CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (overlapRingEquiv K 0 1 (by decide)).apply_symm_apply r
    rw [h, Spec.map_id] <;> rfl
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).toRingHom ≫
        CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (overlapRingEquiv K 0 1 (by decide)).symm_apply_apply r
    rw [h, Spec.map_id]

def projLeg : (b : Bool) → productChartSpec K 0 1 ⟶ projSpecAt K b
  | false => Spec.map (CommRingCat.ofHom (firstOverlapMap K 0 1))
  | true => Spec.map (CommRingCat.ofHom (secondOverlapMap K 0 1))

theorem chart_leg_comparison (b : Bool) :
    (overlapComparison K).hom ≫ baseLeg K b =
      projLeg K b ≫ (affineComparison K b).hom := by
  cases b
  · change Spec.map (CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K[X] (Laurent K))) =
      Spec.map (CommRingCat.ofHom (firstOverlapMap K 0 1)) ≫
        Spec.map (CommRingCat.ofHom (chartRingEquiv K 0 1 (by decide)).symm.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change overlapRingEquiv K 0 1 (by decide) (algebraMap K[X] (Laurent K) p) =
      firstOverlapMap K 0 1 ((chartRingEquiv K 0 1 (by decide)).symm p)
    rw [chartRingEquiv_symm_apply]
    exact overlap_equiv_polynomial K 0 1 (by decide) p
  · change Spec.map (CommRingCat.ofHom (overlapRingEquiv K 0 1 (by decide)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (baseInversion K).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K[X] (Laurent K)))) =
      Spec.map (CommRingCat.ofHom (secondOverlapMap K 0 1)) ≫
        Spec.map (CommRingCat.ofHom (chartRingEquiv K 1 0 (by decide)).symm.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change overlapRingEquiv K 0 1 (by decide)
      (baseFlip K (algebraMap K[X] (Laurent K) p)) =
        secondOverlapMap K 0 1 ((chartRingEquiv K 1 0 (by decide)).symm p)
    rw [chartRingEquiv_symm_apply]
    exact congrArg (fun f : K[X] →+* ProductChart K 0 1 => f p)
      (overlap_second_ring K 0 1 (by decide))

theorem proj_overlap_gluing :
    projLeg K false ≫ projInc K false = projLeg K true ≫ projInc K true := by
  apply (cancel_epi (projectiveOverlapIso K 0 1).hom).mp
  rw [← Category.assoc, ← Category.assoc]
  change ((projectiveOverlapIso K 0 1).hom ≫
    Spec.map (CommRingCat.ofHom (firstOverlapMap K 0 1))) ≫ standardChart K 0 =
    ((projectiveOverlapIso K 0 1).hom ≫
      Spec.map (CommRingCat.ofHom (secondOverlapMap K 0 1))) ≫ standardChart K 1
  rw [projective_overlap_first, projective_overlap_second]
  exact pullback.condition

def affineToProj (b : Bool) : affineLine K ⟶ projectiveLine K :=
  (affineComparison K b).inv ≫ projInc K b

theorem base_legs_to_proj :
    baseLeg K false ≫ affineToProj K false = baseLeg K true ≫ affineToProj K true := by
  apply (cancel_epi (overlapComparison K).hom).mp
  simp only [affineToProj, ← Category.assoc]
  rw [chart_leg_comparison K false, chart_leg_comparison K true]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact proj_overlap_gluing K

def projCocone : Cocone (baseDiagram K) where
  pt := projectiveLine K
  ι :=
    { app := fun i => match i with
        | none => baseLeg K false ≫ affineToProj K false
        | some b => affineToProj K b
      naturality := by
        intro i j f
        change WidePushoutShape.Hom i j at f
        cases f with
        | id =>
          change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
          simp
        | init b =>
          change baseLeg K b ≫ affineToProj K b =
            (baseLeg K false ≫ affineToProj K false) ≫ 𝟙 _
          rw [Category.comp_id]
          cases b
          · rfl
          · exact (base_legs_to_proj K).symm }

def gluedToProj : gluedLine K ⟶ projectiveLine K :=
  colimit.desc (baseDiagram K) (projCocone K)

theorem glued_to_proj_chart (b : Bool) :
    baseChartInclusion K b ≫ gluedToProj K = affineToProj K b :=
  colimit.ι_desc (projCocone K) (some b)


end
end PaperIII.LevelFiveProjDiagramComparison
