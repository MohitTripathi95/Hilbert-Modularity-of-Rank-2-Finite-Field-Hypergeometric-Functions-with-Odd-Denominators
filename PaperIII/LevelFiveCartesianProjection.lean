import PaperIII.LevelFiveChartRankTwo
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Cartesian chart squares for the actual glued projection.
The proof uses the colimit point relation for the two wide spans and
the localization basic opens. No global pullback or finiteness
hypothesis is added. Properness here is relative to the glued base;
its identification with projective space and absolute smoothness
remain separate. -/
namespace PaperIII.LevelFiveCartesianProjection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveGluedCurve
open LevelFiveProjectiveBase LevelFiveChartRankTwo
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] [CharZero K]

theorem affine_overlap_range (p : K[X]) :
    chartProjection p ⁻¹ᵁ (baseOpen K).opensRange = (openInclusion p).opensRange := by
  have hbase : (baseOpen K).opensRange = PrimeSpectrum.basicOpen (X : K[X]) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of K[X]) (X : K[X])
  have hcurve : (openInclusion p).opensRange = PrimeSpectrum.basicOpen (horizontal p) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (ChartRing p)) (horizontal p)
  change chartProjection p ⁻¹ᵁ (baseOpen K).opensRange = (openInclusion p).opensRange
  rw [hbase, hcurve]
  exact SpecMap_preimage_basicOpen (CommRingCat.ofHom (algebraMap K[X] (ChartRing p))) (X : K[X])

theorem affine_overlap_pullback (p : K[X]) :
    IsPullback (overlapProjection p) (openInclusion p) (baseOpen K) (chartProjection p) :=
  IsOpenImmersion.isPullback _ _ _ _ (projection_left_square p) (affine_overlap_range p)

section WideSpan
variable (F : WidePushoutShape Bool ⥤ Scheme.{u})
variable [∀ {i j : WidePushoutShape Bool} (f : i ⟶ j), IsOpenImmersion (F.map f)]
variable [(F ⋙ Scheme.forget).IsLocallyDirected]

theorem wide_chart_surjective (x : ↥(colimit F)) :
    ∃ (b : Bool) (y : F.obj (some b)), colimit.ι F (some b) y = x := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
  cases i with
  | none =>
    refine ⟨false, F.map (WidePushoutShape.Hom.init false) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, colimit.w]
    exact hy
  | some b => exact ⟨b,y,hy⟩

theorem wide_distinct_chart_overlap {b c : Bool} (hbc : b ≠ c)
    (x : F.obj (some b)) (y : F.obj (some c))
    (h : colimit.ι F (some b) x = colimit.ι F (some c) y) :
    ∃ z : F.obj none, F.map (WidePushoutShape.Hom.init b) z = x := by
  obtain ⟨k,fi,fj,z,hx,hy⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp h
  cases k with
  | none =>
    change WidePushoutShape.Hom none (some b) at fi
    cases fi
    exact ⟨z,hx⟩
  | some d =>
    change WidePushoutShape.Hom (some d) (some b) at fi
    change WidePushoutShape.Hom (some d) (some c) at fj
    cases fi
    cases fj
    exact (hbc rfl).elim
end WideSpan

theorem base_chart_surjective (x : gluedLine K) :
    ∃ (b : Bool) (y : affineLine K), baseChartInclusion K b y = x := by
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((baseDiagram K).map f) := fun f => baseDiagram_open K f
  letI : ((baseDiagram K) ⋙ Scheme.forget).IsLocallyDirected := by
    unfold baseDiagram
    infer_instance
  exact wide_chart_surjective (baseDiagram K) x

theorem curve_chart_surjective (t : K) (x : gluedCurve t) :
    ∃ (b : Bool) (y : chartAt t b), chartInclusion t b y = x := by
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((gluingDiagram t).map f) := fun f => gluingDiagram_open t f
  letI : ((gluingDiagram t) ⋙ Scheme.forget).IsLocallyDirected := by
    unfold gluingDiagram
    infer_instance
  exact wide_chart_surjective (gluingDiagram t) x

theorem base_distinct_chart_overlap {b c : Bool} (hbc : b ≠ c)
    (x y : affineLine K) (h : baseChartInclusion K b x = baseChartInclusion K c y) :
    ∃ z : puncturedLine K, baseLeg K b z = x := by
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
      IsOpenImmersion ((baseDiagram K).map f) := fun f => baseDiagram_open K f
  letI : ((baseDiagram K) ⋙ Scheme.forget).IsLocallyDirected := by
    unfold baseDiagram
    infer_instance
  exact wide_distinct_chart_overlap (baseDiagram K) hbc x y h

theorem base_leg_mem_open (b : Bool) (z : puncturedLine K) :
    baseLeg K b z ∈ Set.range (baseOpen K) := by
  cases b
  · exact ⟨z,rfl⟩
  · exact ⟨(baseTransition K).hom z,rfl⟩

theorem curve_overlap_of_base_open (t : K) (b : Bool) (y : chartAt t b)
    (h : chartProjectionAt t b y ∈ Set.range (baseOpen K)) :
    y ∈ Set.range (overlapToChart t b) := by
  cases b
  · change chartProjection (sextic t) y ∈ Set.range (baseOpen K) at h
    change y ∈ (openInclusion (sextic t)).opensRange
    rw [← affine_overlap_range]
    exact h
  · change chartProjection (infinitySextic t) y ∈ Set.range (baseOpen K) at h
    have hy : y ∈ (openInclusion (infinitySextic t)).opensRange := by
      rw [← affine_overlap_range]
      exact h
    change y ∈ Set.range (openInclusion (infinitySextic t)) at hy
    obtain ⟨z,hz⟩ := hy
    refine ⟨(transitionIso t).inv z, ?_⟩
    change ((transitionIso t).hom ≫ openInclusion (infinitySextic t))
      ((transitionIso t).inv z) = y
    have hzi : (transitionIso t).hom ((transitionIso t).inv z) = z := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    calc
      _ = openInclusion (infinitySextic t) ((transitionIso t).hom ((transitionIso t).inv z)) :=
        Scheme.Hom.comp_apply _ _ _
      _ = openInclusion (infinitySextic t) z := congrArg (fun a => openInclusion (infinitySextic t) a) hzi
      _ = y := hz

theorem overlap_gluing_all (t : K) (b c : Bool) :
    overlapToChart t b ≫ chartInclusion t b =
      overlapToChart t c ≫ chartInclusion t c := by
  cases b <;> cases c
  · rfl
  · exact glued_overlap t
  · exact (glued_overlap t).symm
  · rfl

attribute [local instance] chartInclusion_open baseChartInclusion_open

theorem global_chart_range (t : K) (b : Bool) :
    gluedProjection t ⁻¹ᵁ (baseChartInclusion K b).opensRange =
      (chartInclusion t b).opensRange := by
  ext x
  change gluedProjection t x ∈ Set.range (baseChartInclusion K b) ↔
    x ∈ Set.range (chartInclusion t b)
  constructor
  · intro hx
    obtain ⟨c,y,hy⟩ := curve_chart_surjective t x
    by_cases hcb : c = b
    · subst c
      exact ⟨y,hy⟩
    · obtain ⟨z,hz⟩ := hx
      have he : baseChartInclusion K c (chartProjectionAt t c y) =
          baseChartInclusion K b z := by
        rw [← Scheme.Hom.comp_apply, ← glued_projection_chart, Scheme.Hom.comp_apply, hy]
        exact hz.symm
      obtain ⟨w,hw⟩ := base_distinct_chart_overlap hcb _ _ he
      have hm : chartProjectionAt t c y ∈ Set.range (baseOpen K) := by
        rw [← hw]
        exact base_leg_mem_open c w
      obtain ⟨v,hv⟩ := curve_overlap_of_base_open t c y hm
      refine ⟨overlapToChart t b v, ?_⟩
      rw [← Scheme.Hom.comp_apply, overlap_gluing_all t b c, Scheme.Hom.comp_apply, hv,hy]
  · rintro ⟨y,rfl⟩
    refine ⟨chartProjectionAt t b y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← glued_projection_chart, Scheme.Hom.comp_apply]

theorem global_chart_pullback (t : K) (b : Bool) :
    IsPullback (chartProjectionAt t b) (chartInclusion t b)
      (baseChartInclusion K b) (gluedProjection t) := by
  letI := chartInclusion_open t b
  letI := baseChartInclusion_open K b
  exact IsOpenImmersion.isPullback _ _ _ _ (glued_projection_chart t b)
    (global_chart_range t b)

def baseTwoCover : (gluedLine K).OpenCover where
  I₀ := Bool
  X := fun _ => affineLine K
  f := baseChartInclusion K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨base_chart_surjective, fun b => baseChartInclusion_open K b⟩

theorem chart_at_finite (t : K) (b : Bool) : IsFinite (chartProjectionAt t b) := by
  cases b
  · exact chart_projection_finite (sextic t)
  · exact chart_projection_finite (infinitySextic t)

theorem chart_projection_flat (p : K[X]) : Flat (chartProjection p) := by
  letI : Module.Free K[X] (ChartRing p) := chart_module_free p
  have hf : Module.Flat K[X] (ChartRing p) := Module.Flat.of_free
  apply Flat.SpecMap_iff.mpr
  change (algebraMap K[X] (ChartRing p)).Flat
  exact RingHom.flat_algebraMap_iff.mpr hf

theorem chart_at_flat (t : K) (b : Bool) : Flat (chartProjectionAt t b) := by
  cases b
  · exact chart_projection_flat (sextic t)
  · exact chart_projection_flat (infinitySextic t)

theorem glued_projection_finite (t : K) : IsFinite (gluedProjection t) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) (baseTwoCover (K := K))).mpr
  intro b
  change Bool at b
  change IsFinite (pullback.snd (gluedProjection t) (baseChartInclusion K b))
  have h := (global_chart_pullback t b).flip
  rw [← h.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) h.isoPullback.inv
    (chartProjectionAt t b)).mpr (chart_at_finite t b)

theorem glued_projection_flat (t : K) : Flat (gluedProjection t) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) (baseTwoCover (K := K))).mpr
  intro b
  change Bool at b
  change Flat (pullback.snd (gluedProjection t) (baseChartInclusion K b))
  have h := (global_chart_pullback t b).flip
  rw [← h.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso (@Flat) h.isoPullback.inv
    (chartProjectionAt t b)).mpr (chart_at_flat t b)

theorem glued_projection_proper (t : K) : IsProper (gluedProjection t) := by
  letI := glued_projection_finite t
  infer_instance

end
end PaperIII.LevelFiveCartesianProjection
