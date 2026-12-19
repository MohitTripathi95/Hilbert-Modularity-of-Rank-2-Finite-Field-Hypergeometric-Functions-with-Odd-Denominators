import PaperIII.ActualPointedSectionPullback

/-! Compatible geometric lifts along a tower of actual scheme
transition maps. The equivalence is equivariant on underlying sets.
An adic local system comparison requires identification of its finite
locally constant quotients with such a tower. -/
namespace PaperIII.SectionTowerPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ActualPointedSectionPullback SectionStalkAction
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    {U : Scheme.{u}} (ξ : Spec (CommRingCat.of K) ⟶ U)
    {Y : ℕ → Scheme.{u}} (f : ∀ n, Y n ⟶ U)
    (r : ∀ n, Y (n+1) ⟶ Y n) (hr : ∀ n, r n ≫ f n = f (n+1))

def transition (n : ℕ) : pullback (f (n+1)) ξ ⟶ pullback (f n) ξ :=
  pullback.lift (pullback.fst (f (n+1)) ξ ≫ r n) (pullback.snd (f (n+1)) ξ)
    (by rw [Category.assoc,hr n,pullback.condition])

abbrev Sections :=
  {x : ∀ n, SectionLift K Ω ξ (f n) // ∀ n, (x (n+1)).1 ≫ r n = (x n).1}

abbrev Pullbacks :=
  {y : ∀ n, PulledLift K Ω ξ (f n) //
    ∀ n, (y (n+1)).1 ≫ transition K ξ f r hr n = (y n).1}

def towerEquiv : Sections K Ω ξ f r ≃ Pullbacks K Ω ξ f r hr where
  toFun x := ⟨fun n => sectionPullbackEquiv K Ω ξ (f n) (x.1 n), by
    intro n
    apply pullback.hom_ext
    · simp [sectionPullbackEquiv,transition,Category.assoc,x.2 n]
    · simp [transition,sectionPullbackEquiv,Category.assoc]⟩
  invFun y := ⟨fun n => (sectionPullbackEquiv K Ω ξ (f n)).symm (y.1 n), by
    intro n
    change ((y.1 (n+1)).1 ≫ pullback.fst (f (n+1)) ξ) ≫ r n =
      (y.1 n).1 ≫ pullback.fst (f n) ξ
    have h := congrArg (fun g => g ≫ pullback.fst (f n) ξ) (y.2 n)
    simpa only [Category.assoc,transition,pullback.lift_fst] using h⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (sectionPullbackEquiv K Ω ξ (f n)).symm_apply_apply (x.1 n)
  right_inv y := by
    apply Subtype.ext
    funext n
    exact (sectionPullbackEquiv K Ω ξ (f n)).apply_symm_apply (y.1 n)

def towerAction (σ : Ω ≃ₐ[K] Ω) (x : Sections K Ω ξ f r) : Sections K Ω ξ f r :=
  ⟨fun n => sectionAction K Ω ξ (f n) σ (x.1 n), by
    intro n
    change (specAutomorphism K Ω σ ≫ (x.1 (n+1)).1) ≫ r n =
      specAutomorphism K Ω σ ≫ (x.1 n).1
    rw [Category.assoc,x.2 n]⟩

def pullbackAction (σ : Ω ≃ₐ[K] Ω) (y : Pullbacks K Ω ξ f r hr) :
    Pullbacks K Ω ξ f r hr :=
  ⟨fun n => pulledAction K Ω ξ (f n) σ (y.1 n), by
    intro n
    change (specAutomorphism K Ω σ ≫ (y.1 (n+1)).1) ≫ transition K ξ f r hr n =
      specAutomorphism K Ω σ ≫ (y.1 n).1
    rw [Category.assoc,y.2 n]⟩

theorem tower_equivariant (σ : Ω ≃ₐ[K] Ω) (x : Sections K Ω ξ f r) :
    towerEquiv K Ω ξ f r hr (towerAction K Ω ξ f r σ x) =
      pullbackAction K Ω ξ f r hr σ (towerEquiv K Ω ξ f r hr x) := by
  apply Subtype.ext
  funext n
  exact sectionPullback_equivariant K Ω ξ (f n) σ (x.1 n)

theorem evaluation_at_level (x : Sections K Ω ξ f r) (n : ℕ) :
    (towerEquiv K Ω ξ f r hr x).1 n =
      sectionPullbackEquiv K Ω ξ (f n) (x.1 n) := rfl

end
end PaperIII.SectionTowerPullback
