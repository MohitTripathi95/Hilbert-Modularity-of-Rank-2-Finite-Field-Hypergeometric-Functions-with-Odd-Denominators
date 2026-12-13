import PaperIII.LevelFiveChartOverlap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Actual scheme obtained by gluing the two chart spectra along their
isomorphic principal opens. Properness, smoothness, genus and the
comparison to the invariant function field are not yet claimed. -/
namespace PaperIII.LevelFiveGluedCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap
noncomputable section
universe u
set_option maxHeartbeats 2000000
variable {K : Type u} [Field K] [CharZero K] (t : K)

abbrev chartSpec (p : K[X]) : Scheme.{u} := Spec (CommRingCat.of (ChartRing p))
abbrev overlapSpec (p : K[X]) : Scheme.{u} := Spec (CommRingCat.of (Overlap p))

def openInclusion (p : K[X]) : overlapSpec p ⟶ chartSpec p :=
  Spec.map (CommRingCat.ofHom (algebraMap (ChartRing p) (Overlap p)))

instance openInclusion_open (p : K[X]) : IsOpenImmersion (openInclusion p) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (ChartRing p) (Overlap p))))
  exact IsOpenImmersion.of_isLocalization (horizontal p)

def transitionIso : overlapSpec (sextic t) ≅ overlapSpec (infinitySextic t) where
  hom := Spec.map (CommRingCat.ofHom (overlapEquiv t).symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (overlapEquiv t).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (overlapEquiv t).toRingHom ≫
        CommRingCat.ofHom (overlapEquiv t).symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (overlapEquiv t).symm_apply_apply a
    -- Spec reverses ring maps.
    rw [h,Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (overlapEquiv t).symm.toRingHom ≫
        CommRingCat.ofHom (overlapEquiv t).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact (overlapEquiv t).apply_symm_apply a
    rw [h,Spec.map_id]

def chartAt : Bool → Scheme.{u}
  | false => chartSpec (sextic t)
  | true => chartSpec (infinitySextic t)

def overlapToChart : (b : Bool) → overlapSpec (sextic t) ⟶ chartAt t b
  | false => openInclusion (sextic t)
  | true => (transitionIso t).hom ≫ openInclusion (infinitySextic t)

instance overlapToChart_open (b : Bool) : IsOpenImmersion (overlapToChart t b) := by
  cases b
  · change IsOpenImmersion (openInclusion (sextic t))
    infer_instance
  · change IsOpenImmersion ((transitionIso t).hom ≫ openInclusion (infinitySextic t))
    infer_instance

abbrev gluingDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (overlapSpec (sextic t)) (chartAt t) (overlapToChart t)

instance gluingDiagram_open {i j : WidePushoutShape Bool}
    (f : i ⟶ j) : IsOpenImmersion ((gluingDiagram t).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id X =>
    cases X with
    | none =>
      change IsOpenImmersion (𝟙 (overlapSpec (sextic t)) : overlapSpec (sextic t) ⟶ overlapSpec (sextic t))
      infer_instance
    | some b =>
      change IsOpenImmersion (𝟙 (chartAt t b) : chartAt t b ⟶ chartAt t b)
      infer_instance
  | init b =>
    change IsOpenImmersion (overlapToChart t b)
    exact overlapToChart_open t b

def gluedCurve : Scheme.{u} := colimit (gluingDiagram t)

def chartInclusion (b : Bool) : chartAt t b ⟶ gluedCurve t :=
  colimit.ι (gluingDiagram t) (some b)

theorem chartInclusion_open (b : Bool) : IsOpenImmersion (chartInclusion t b) := by
  change IsOpenImmersion (colimit.ι (gluingDiagram t) (some b))
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((gluingDiagram t).map f) := fun f => gluingDiagram_open t f
  letI : ((gluingDiagram t) ⋙ Scheme.forget).IsLocallyDirected := by
    unfold gluingDiagram
    infer_instance
  exact inferInstanceAs (IsOpenImmersion (colimit.ι (gluingDiagram t) (some b)))

theorem glued_overlap :
    overlapToChart t false ≫ chartInclusion t false =
      overlapToChart t true ≫ chartInclusion t true := by
  change (gluingDiagram t).map (WidePushoutShape.Hom.init false) ≫
      colimit.ι (gluingDiagram t) (some false) =
    (gluingDiagram t).map (WidePushoutShape.Hom.init true) ≫
      colimit.ι (gluingDiagram t) (some true)
  rw [colimit.w,colimit.w]

end
end PaperIII.LevelFiveGluedCurve
