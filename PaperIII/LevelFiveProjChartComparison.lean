import PaperIII.LevelFiveProjOverlap
import PaperIII.LevelFiveProjInverse

/-! The actual standard affine charts of Proj and their actual scheme
pullback. These compatibility statements concern the pinned Mathlib Proj,
not a replacement abstract projective line. -/
namespace PaperIII.LevelFiveProjChartComparison
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveProjectiveBase LevelFiveStructuralMap LevelFiveProjStandardCharts
open LevelFiveProjDehomogenization LevelFiveProjInverse LevelFiveProjOverlap
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K]

def chartAffineIso (i j : Fin 2) (h : j ≠ i) :
    Spec (CommRingCat.of (AwayChart K i)) ≅ affineLine K where
  hom := Spec.map (CommRingCat.ofHom (chartRingEquiv K i j h).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (chartRingEquiv K i j h).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have he : CommRingCat.ofHom (chartRingEquiv K i j h).toRingHom ≫
        CommRingCat.ofHom (chartRingEquiv K i j h).symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (chartRingEquiv K i j h).symm_apply_apply r
    rw [he, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have he : CommRingCat.ofHom (chartRingEquiv K i j h).symm.toRingHom ≫
        CommRingCat.ofHom (chartRingEquiv K i j h).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (chartRingEquiv K i j h).apply_symm_apply r
    rw [he, Spec.map_id]

def productChartSpec (i j : Fin 2) : Scheme.{u} :=
  Spec (CommRingCat.of (ProductChart K i j))

def projectiveOverlapIso (i j : Fin 2) :
    pullback (standardChart K i) (standardChart K j) ≅ productChartSpec K i j :=
  Proj.pullbackAwayιIso (grade K) (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ))
    (coordinate_homogeneous K j) (by decide : 0 < (1 : ℕ)) rfl

theorem projective_overlap_first (i j : Fin 2) :
    (projectiveOverlapIso K i j).hom ≫ Spec.map
      (CommRingCat.ofHom (firstOverlapMap K i j)) = pullback.fst _ _ := by
  exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left (grade K)
    (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ))
    (coordinate_homogeneous K j) (by decide : 0 < (1 : ℕ)) rfl

theorem projective_overlap_second (i j : Fin 2) :
    (projectiveOverlapIso K i j).hom ≫ Spec.map
      (CommRingCat.ofHom (secondOverlapMap K i j)) = pullback.snd _ _ := by
  exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right (grade K)
    (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ))
    (coordinate_homogeneous K j) (by decide : 0 < (1 : ℕ)) rfl

theorem standard_chart_structure (i j : Fin 2) (h : j ≠ i) :
    standardChart K i ≫ projStructure K =
      (chartAffineIso K i j h).hom ≫ affineStructure K := by
  unfold projStructure
  rw [← Category.assoc]
  change (Proj.awayι (grade K) _ (coordinate_homogeneous K i) (by decide : 0 < (1 : ℕ)) ≫
    Proj.toSpecZero (grade K)) ≫ Spec.map (CommRingCat.ofHom (constantEquiv K).toRingHom) = _
  rw [Proj.awayι_toSpecZero]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change HomogeneousLocalization.fromZeroRingHom (grade K) _ (constantHom K a) =
    (chartRingEquiv K i j h).symm (C a)
  apply (chartRingEquiv K i j h).injective
  rw [RingEquiv.apply_symm_apply]
  exact dehom_constant K i a

end
end PaperIII.LevelFiveProjChartComparison
