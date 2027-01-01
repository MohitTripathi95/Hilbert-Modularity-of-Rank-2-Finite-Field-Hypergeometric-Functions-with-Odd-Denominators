import PaperIII.LevelFiveGluedCurve
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The actual two affine lines glued by inversion, and the projection
from the verified glued double cover. The comparison with Proj and
global finiteness are separate from the finite affine chart maps. -/
namespace PaperIII.LevelFiveProjectiveBase
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
noncomputable section
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
variable (K : Type u) [Field K] [CharZero K]

abbrev Laurent := Localization.Away (X : K[X])
def baseCoord : Laurent K := algebraMap K[X] (Laurent K) X
def baseInv : Laurent K := IsLocalization.Away.invSelf (X : K[X])

theorem base_coord_inv : baseCoord K * baseInv K = 1 :=
  IsLocalization.Away.mul_invSelf (X : K[X])

def invertPolynomial : K[X] →ₐ[K] Laurent K := aeval (baseInv K)

theorem invertPolynomial_unit : IsUnit (invertPolynomial K X) := by
  change IsUnit (aeval (baseInv K) (X : K[X]))
  rw [aeval_X]
  exact isUnit_iff_exists_inv.mpr ⟨baseCoord K,(mul_comm _ _).trans (base_coord_inv K)⟩

def baseFlip : Laurent K →ₐ[K] Laurent K :=
  IsLocalization.Away.liftAlgHom (X : K[X]) (invertPolynomial_unit K)

theorem baseFlip_coord : baseFlip K (baseCoord K) = baseInv K := by
  change IsLocalization.Away.lift (X : K[X]) (invertPolynomial_unit K)
    (algebraMap K[X] (Laurent K) X) = _
  rw [IsLocalization.Away.lift_eq]
  change aeval (baseInv K) (X : K[X]) = _
  exact aeval_X _

theorem baseFlip_inv : baseFlip K (baseInv K) = baseCoord K := by
  have h := congrArg (baseFlip K) (base_coord_inv K)
  rw [map_mul,map_one,baseFlip_coord] at h
  calc
    _ = (baseCoord K * baseInv K) * baseFlip K (baseInv K) := by rw [base_coord_inv,one_mul]
    _ = baseCoord K := by rw [mul_assoc,h,mul_one]

theorem baseFlip_involutive : (baseFlip K).comp (baseFlip K) = AlgHom.id K (Laurent K) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  have e : ((baseFlip K).comp (baseFlip K)).comp (IsScalarTower.toAlgHom K K[X] (Laurent K)) =
      IsScalarTower.toAlgHom K K[X] (Laurent K) := by
    apply Polynomial.algHom_ext
    change baseFlip K (baseFlip K (baseCoord K)) = baseCoord K
    rw [baseFlip_coord,baseFlip_inv]
  apply RingHom.ext
  intro r
  exact AlgHom.congr_fun e r

def baseInversion : Laurent K ≃ₐ[K] Laurent K :=
  AlgEquiv.ofAlgHom (baseFlip K) (baseFlip K) (baseFlip_involutive K) (baseFlip_involutive K)

abbrev affineLine : Scheme.{u} := Spec (CommRingCat.of K[X])
abbrev puncturedLine : Scheme.{u} := Spec (CommRingCat.of (Laurent K))

def baseOpen : puncturedLine K ⟶ affineLine K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (Laurent K)))

instance baseOpen_isOpen : IsOpenImmersion (baseOpen K) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap K[X] (Laurent K))))
  exact IsOpenImmersion.of_isLocalization (X : K[X])

def baseTransition : puncturedLine K ≅ puncturedLine K where
  hom := Spec.map (CommRingCat.ofHom (baseInversion K).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (baseInversion K).symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (baseInversion K).symm.toRingHom ≫
        CommRingCat.ofHom (baseInversion K).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (baseInversion K).apply_symm_apply r
    rw [h,Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (baseInversion K).toRingHom ≫
        CommRingCat.ofHom (baseInversion K).symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (baseInversion K).symm_apply_apply r
    rw [h,Spec.map_id]

def baseLeg : Bool → (puncturedLine K ⟶ affineLine K)
  | false => baseOpen K
  | true => (baseTransition K).hom ≫ baseOpen K

instance baseLeg_open (b : Bool) : IsOpenImmersion (baseLeg K b) := by
  cases b
  · change IsOpenImmersion (baseOpen K)
    infer_instance
  · change IsOpenImmersion ((baseTransition K).hom ≫ baseOpen K)
    infer_instance

abbrev baseDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (puncturedLine K) (fun _ => affineLine K) (baseLeg K)

instance baseDiagram_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((baseDiagram K).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f with
  | id =>
    change IsOpenImmersion (𝟙 ((baseDiagram K).obj i))
    infer_instance
  | init b =>
    change IsOpenImmersion (baseLeg K b)
    exact baseLeg_open K b

def gluedLine : Scheme.{u} := colimit (baseDiagram K)

def baseChartInclusion (b : Bool) : affineLine K ⟶ gluedLine K :=
  colimit.ι (baseDiagram K) (some b)

theorem baseChartInclusion_open (b : Bool) : IsOpenImmersion (baseChartInclusion K b) := by
  change IsOpenImmersion (colimit.ι (baseDiagram K) (some b))
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((baseDiagram K).map f) := fun f => baseDiagram_open K f
  letI : ((baseDiagram K) ⋙ Scheme.forget).IsLocallyDirected := by
    unfold baseDiagram
    infer_instance
  exact inferInstanceAs (IsOpenImmersion (colimit.ι (baseDiagram K) (some b)))

variable {K}

def chartProjection (p : K[X]) : chartSpec p ⟶ affineLine K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (ChartRing p)))

theorem chart_projection_finite (p : K[X]) : IsFinite (chartProjection p) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (ChartRing p))))
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K[X] (ChartRing p)))).mpr
  change (algebraMap K[X] (ChartRing p)).Finite
  rw [RingHom.finite_algebraMap]
  have hm : (eqn p).Monic := monic_X_pow_sub_C _ (by decide)
  exact hm.finite_adjoinRoot

theorem chart_projection_proper (p : K[X]) : IsProper (chartProjection p) := by
  letI := chart_projection_finite p
  infer_instance

def overlapPolynomial (p : K[X]) : K[X] →ₐ[K] Overlap p := aeval (coord p)

theorem overlapPolynomial_unit (p : K[X]) : IsUnit (overlapPolynomial p X) := by
  change IsUnit (aeval (coord p) (X : K[X]))
  rw [aeval_X]
  exact IsLocalization.Away.algebraMap_isUnit (horizontal p)

def overlapProjectionRing (p : K[X]) : Laurent K →ₐ[K] Overlap p :=
  IsLocalization.Away.liftAlgHom (X : K[X]) (overlapPolynomial_unit p)

theorem overlapProjection_coord (p : K[X]) :
    overlapProjectionRing p (baseCoord K) = coord p := by
  change IsLocalization.Away.lift (X : K[X]) (overlapPolynomial_unit p)
    (algebraMap K[X] (Laurent K) X) = _
  rw [IsLocalization.Away.lift_eq]
  change aeval (coord p) (X : K[X]) = _
  exact aeval_X _

theorem overlapProjection_inv (p : K[X]) :
    overlapProjectionRing p (baseInv K) = invCoord p := by
  have h := congrArg (overlapProjectionRing p) (base_coord_inv K)
  rw [map_mul,map_one,overlapProjection_coord] at h
  calc
    _ = (invCoord p * coord p) * overlapProjectionRing p (baseInv K) := by
      rw [mul_comm (invCoord p) (coord p),coord_inv,one_mul]
    _ = invCoord p := by rw [mul_assoc,h,mul_one]

def overlapProjection (p : K[X]) : overlapSpec p ⟶ puncturedLine K :=
  Spec.map (CommRingCat.ofHom (overlapProjectionRing p).toRingHom)

theorem projection_left_square (p : K[X]) :
    openInclusion p ≫ chartProjection p = overlapProjection p ≫ baseOpen K := by
  change Spec.map (CommRingCat.ofHom (algebraMap (ChartRing p) (Overlap p))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (ChartRing p))) =
    Spec.map (CommRingCat.ofHom (overlapProjectionRing p).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (Laurent K)))
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  have h : (overlapProjectionRing p).comp (IsScalarTower.toAlgHom K K[X] (Laurent K)) =
      IsScalarTower.toAlgHom K K[X] (Overlap p) := by
    apply Polynomial.algHom_ext
    change overlapProjectionRing p (baseCoord K) = coord p
    exact overlapProjection_coord p
  apply RingHom.ext
  intro r
  exact (AlgHom.congr_fun h r).symm

theorem projection_transition (t : K) :
    (transitionIso t).hom ≫ overlapProjection (infinitySextic t) =
      overlapProjection (sextic t) ≫ (baseTransition K).hom := by
  change Spec.map (CommRingCat.ofHom (overlapEquiv t).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (overlapProjectionRing (infinitySextic t)).toRingHom) =
    Spec.map (CommRingCat.ofHom (overlapProjectionRing (sextic t)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (baseInversion K).toRingHom)
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  let f := (overlapEquiv t).symm.toAlgHom.comp (overlapProjectionRing (infinitySextic t))
  let g := (overlapProjectionRing (sextic t)).comp (baseFlip K)
  have h : f = g := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    have h' : f.comp (IsScalarTower.toAlgHom K K[X] (Laurent K)) =
        g.comp (IsScalarTower.toAlgHom K K[X] (Laurent K)) := by
      apply Polynomial.algHom_ext
      change (overlapEquiv t).symm (overlapProjectionRing (infinitySextic t) (baseCoord K)) =
        overlapProjectionRing (sextic t) (baseFlip K (baseCoord K))
      rw [overlapProjection_coord,baseFlip_coord,overlapProjection_inv]
      change flip _ _ (reverse_at_affine t) (coord (infinitySextic t)) = invCoord (sextic t)
      exact flip_coord _ _ (reverse_at_affine t)
    apply RingHom.ext
    intro r
    exact AlgHom.congr_fun h' r
  exact congrArg AlgHom.toRingHom h

def chartProjectionAt (t : K) : (b : Bool) → chartAt t b ⟶ affineLine K
  | false => chartProjection (sextic t)
  | true => chartProjection (infinitySextic t)

theorem projection_leg (t : K) (b : Bool) :
    overlapToChart t b ≫ chartProjectionAt t b =
      overlapProjection (sextic t) ≫ baseLeg K b := by
  cases b
  · exact projection_left_square (sextic t)
  · change ((transitionIso t).hom ≫ openInclusion (infinitySextic t)) ≫
        chartProjection (infinitySextic t) =
      overlapProjection (sextic t) ≫ ((baseTransition K).hom ≫ baseOpen K)
    rw [Category.assoc,projection_left_square,← Category.assoc,projection_transition,Category.assoc]

def projectionNatTrans (t : K) : gluingDiagram t ⟶ baseDiagram K where
  app i := match i with
    | none => overlapProjection (sextic t)
    | some b => chartProjectionAt t b
  naturality := by
    intro i j f
    change WidePushoutShape.Hom i j at f
    cases f with
    | id =>
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp
    | init b => exact projection_leg t b

def gluedProjection (t : K) : gluedCurve t ⟶ gluedLine K :=
  colimMap (projectionNatTrans t)

theorem glued_projection_chart (t : K) (b : Bool) :
    chartInclusion t b ≫ gluedProjection t =
      chartProjectionAt t b ≫ baseChartInclusion K b := by
  change colimit.ι (gluingDiagram t) (some b) ≫ colimMap (projectionNatTrans t) =
    (projectionNatTrans t).app (some b) ≫ colimit.ι (baseDiagram K) (some b)
  exact ι_colimMap (projectionNatTrans t) (some b)

end
end PaperIII.LevelFiveProjectiveBase
