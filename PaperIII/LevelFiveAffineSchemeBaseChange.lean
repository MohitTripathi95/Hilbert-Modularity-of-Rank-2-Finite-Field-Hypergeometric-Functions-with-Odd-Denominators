import PaperIII.LevelFiveChartScalarExtension
import PaperIII.LevelFiveStructuralMap
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual scheme pullbacks of the affine charts under a field extension.
The remaining global base-change comparison must also match the
principal opens, their transition isomorphisms, and the glued colimit. -/
namespace PaperIII.LevelFiveAffineSchemeBaseChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Algebra
open scoped TensorProduct
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveChartScalarExtension
noncomputable section
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [CharZero K] [CharZero L]

def fieldExtension : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

def chartGroundMap (p : K[X]) : chartSpec p ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing p)))

def chartPullbackIso (p : K[X]) :
    pullback (fieldExtension K L) (chartGroundMap K p) ≅
      chartSpec (p.map (algebraMap K L)) :=
  (pullbackSpecIso K L (ChartRing p)).trans
    (Scheme.Spec.mapIso (chartTensorEquiv K L p).toRingEquiv.toCommRingCatIso.symm.op)

def affinePullbackIso (t : K) :
    pullback (fieldExtension K L) (chartGroundMap K (sextic t)) ≅
      chartSpec (sextic (algebraMap K L t)) := by
  rw [← sextic_map K L t]
  exact chartPullbackIso K L (sextic t)

def infinityPullbackIso (t : K) :
    pullback (fieldExtension K L) (chartGroundMap K (infinitySextic t)) ≅
      chartSpec (infinitySextic (algebraMap K L t)) := by
  rw [← infinity_sextic_map K L t]
  exact chartPullbackIso K L (infinitySextic t)

theorem chartPullback_over_extension (p : K[X]) :
    (chartPullbackIso K L p).hom ≫
      chartGroundMap L (p.map (algebraMap K L)) = pullback.fst _ _ := by
  change (pullbackSpecIso K L (ChartRing p)).hom ≫
    (Spec.map (CommRingCat.ofHom (chartTensorEquiv K L p).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L (ChartRing (p.map (algebraMap K L)))))) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap L (ChartRing (p.map (algebraMap K L)))) ≫
      CommRingCat.ofHom (chartTensorEquiv K L p).symm.toRingHom =
      CommRingCat.ofHom (algebraMap L (L ⊗[K] ChartRing p)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (chartTensorEquiv K L p).symm.commutes a
  rw [h]
  exact pullbackSpecIso_hom_fst' K L (ChartRing p)

end
end PaperIII.LevelFiveAffineSchemeBaseChange
