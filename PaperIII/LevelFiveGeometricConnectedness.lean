import PaperIII.LevelFiveAbsoluteProperness
import PaperIII.LevelFiveCurveConnectedness
import PaperIII.LevelFiveCurveSmoothness
import PaperIII.LevelFiveAffineSchemeBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Irreducibility after every field extension through flat pullback of
the dense affine chart, whose scalar extension is already explicit. -/
namespace PaperIII.LevelFiveGeometricConnectedness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LevelFiveGluedCurve LevelFiveStructuralMap LevelFiveSexticGeometry
open LevelFiveCurveConnectedness LevelFiveAffineSchemeBaseChange
open LevelFiveProjectiveBase LevelFiveIntegralCharts
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem dense_open_flat_pullback {X U Y : Scheme.{u}} [IrreducibleSpace X] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ X) [Flat p] :
    Dense (Set.range (pullback.snd j p)) := by
  rw [Scheme.Pullback.range_snd]
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  have hgen : genericPoint X ∈ Set.range j :=
    (genericPoint_specializes (j u)).mem_open j.isOpenEmbedding.isOpen_range ⟨u,rfl⟩
  intro y
  obtain ⟨z,hzy,hz⟩ := Flat.generalizingMap p (genericPoint_specializes (p y))
  have hz' : z ∈ p ⁻¹' Set.range j := by
    change p z ∈ Set.range j
    rwa [hz]
  exact closure_mono (Set.singleton_subset_iff.mpr hz') hzy.mem_closure

variable {K : Type u} [Field K] [CharZero K] (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1)
variable (L : Type u) [Field L] [Algebra K L]

theorem affine_structure_identity :
    chartInclusion t false ≫ curveStructure t = chartGroundMap K (sextic t) := by
  rw [curve_structure_chart]
  exact chart_structure_algebraMap (sextic t)

include ht ht1 in
theorem extended_chart_irreducible :
    IrreducibleSpace ↥(pullback (chartInclusion t false)
      (pullback.fst (curveStructure t) (fieldExtension K L)) : Scheme.{u}) := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h0 : algebraMap K L t ≠ 0 := by
    intro h
    exact ht ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have h1 : algebraMap K L t ≠ 1 := by
    intro h
    exact ht1 ((algebraMap K L).injective (h.trans (map_one _).symm))
  rw [(pullbackRightPullbackFstIso (curveStructure t) (fieldExtension K L)
    (chartInclusion t false)).hom.homeomorph.irreducibleSpace_iff]
  rw [(pullback.congrHom (affine_structure_identity t)
    (rfl : fieldExtension K L = fieldExtension K L)).hom.homeomorph.irreducibleSpace_iff]
  rw [(pullbackSymmetry (chartGroundMap K (sextic t)) (fieldExtension K L)).hom.homeomorph.irreducibleSpace_iff]
  rw [(affinePullbackIso K L t).hom.homeomorph.irreducibleSpace_iff]
  exact chart_at_irreducible (algebraMap K L t) h0 h1 false

include ht ht1 in
theorem extended_curve_irreducible :
    IrreducibleSpace ↥(pullback (curveStructure t) (fieldExtension K L) : Scheme.{u}) := by
  letI : IrreducibleSpace (gluedCurve t) := glued_curve_irreducible t ht ht1
  letI : IrreducibleSpace (chartAt t false) := chart_at_irreducible t ht ht1 false
  letI : IsOpenImmersion (chartInclusion t false) := chartInclusion_open t false
  let p := pullback.fst (curveStructure t) (fieldExtension K L)
  letI : Flat (fieldExtension K L) := inferInstance
  letI : Flat p := by unfold p; infer_instance
  letI : IrreducibleSpace ↥(pullback (chartInclusion t false) p : Scheme.{u}) :=
    extended_chart_irreducible t ht ht1 L
  let j := pullback.snd (chartInclusion t false) p
  have hd : Dense (Set.range j) := dense_open_flat_pullback (chartInclusion t false) p
  have hi : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ j.continuous.continuousOn
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set ↥(pullback (curveStructure t) (fieldExtension K L) : Scheme.{u}))
  rw [← hd.closure_eq]
  exact hi.closure

include ht ht1 in
theorem geometrically_irreducible_curve : GeometricallyIrreducible (curveStructure t) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro L _ _
  exact extended_curve_irreducible t ht ht1 L

include ht ht1 in
theorem geometrically_connected_curve : GeometricallyConnected (curveStructure t) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro L _ _
  letI := extended_curve_irreducible t ht ht1 L
  exact inferInstanceAs (ConnectedSpace ↥(pullback (curveStructure t) (fieldExtension K L) : Scheme.{u}))

include ht ht1 in
theorem smooth_proper_geometrically_connected :
    Smooth (curveStructure t) ∧ IsProper (curveStructure t) ∧
      GeometricallyConnected (curveStructure t) :=
  ⟨LevelFiveCurveSmoothness.curve_structure_smooth t ht ht1,
    LevelFiveAbsoluteProperness.actual_curve_proper K t,
    geometrically_connected_curve t ht ht1⟩

end
end PaperIII.LevelFiveGeometricConnectedness
