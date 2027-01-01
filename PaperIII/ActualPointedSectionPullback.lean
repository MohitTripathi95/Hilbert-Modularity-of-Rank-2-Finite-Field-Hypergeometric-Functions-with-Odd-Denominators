import PaperIII.ActualSectionFiniteEtaleMonodromy

/-! The actual geometric lifts of a section identify with the pointed
geometric lifts on its scheme-theoretic pullback. This comparison
commutes with the actual field automorphisms, before passing to lisse
adic sheaves and the continuous representation correspondence. -/
namespace PaperIII.ActualPointedSectionPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
variable {U Y : Scheme.{u}} (ξ : Spec (CommRingCat.of K) ⟶ U) (f : Y ⟶ U)

def fieldPoint : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω))

theorem fieldPoint_fixed (σ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω σ ≫ fieldPoint K Ω = fieldPoint K Ω := by
  unfold specAutomorphism fieldPoint
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes a

abbrev SectionLift := {a : Spec (CommRingCat.of Ω) ⟶ Y //
  a ≫ f = sectionGeometricPoint U K Ω ξ}

abbrev PulledLift := {a : Spec (CommRingCat.of Ω) ⟶ pullback f ξ //
  a ≫ pullback.snd f ξ = fieldPoint K Ω}

def sectionPullbackEquiv : SectionLift K Ω ξ f ≃ PulledLift K Ω ξ f where
  toFun a := ⟨pullback.lift a.1 (fieldPoint K Ω) a.2, by rw [pullback.lift_snd]⟩
  invFun a := ⟨a.1 ≫ pullback.fst f ξ, by
    change (a.1 ≫ pullback.fst f ξ) ≫ f = fieldPoint K Ω ≫ ξ
    rw [Category.assoc, pullback.condition, ← Category.assoc, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    exact pullback.lift_fst _ _ _
  right_inv a := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd, a.2]

def sectionAction (σ : Ω ≃ₐ[K] Ω) (a : SectionLift K Ω ξ f) :
    SectionLift K Ω ξ f :=
  ⟨specAutomorphism K Ω σ ≫ a.1, by
    rw [Category.assoc, a.2, specAutomorphism_over U K Ω ξ σ]⟩

def pulledAction (σ : Ω ≃ₐ[K] Ω) (a : PulledLift K Ω ξ f) :
    PulledLift K Ω ξ f :=
  ⟨specAutomorphism K Ω σ ≫ a.1, by
    rw [Category.assoc, a.2, fieldPoint_fixed]⟩

theorem sectionPullback_equivariant (σ : Ω ≃ₐ[K] Ω) (a : SectionLift K Ω ξ f) :
    sectionPullbackEquiv K Ω ξ f (sectionAction K Ω ξ f σ a) =
    pulledAction K Ω ξ f σ (sectionPullbackEquiv K Ω ξ f a) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp [sectionPullbackEquiv,sectionAction,pulledAction,Category.assoc]
  · simp [sectionPullbackEquiv,sectionAction,pulledAction,Category.assoc,fieldPoint_fixed]

theorem sectionPullback_finite [IsFinite f] : IsFinite (pullback.snd f ξ) := by
  infer_instance

theorem sectionPullback_etale [Etale f] : Etale (pullback.snd f ξ) := by
  infer_instance

end
end PaperIII.ActualPointedSectionPullback
