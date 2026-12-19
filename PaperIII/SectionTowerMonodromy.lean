import PaperIII.SectionTowerPullback
import PaperIII.SectionStalkGroup

/-! Actual compatible geometric lifts carry the section Galois action.
The pullback equivalence intertwines actions on the whole tower, not
merely individual stages. The lisse adic comparison requires realizing
the chosen finite locally constant quotients by these towers. -/
namespace PaperIII.SectionTowerMonodromy
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SectionTowerPullback SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    {U : Scheme.{u}} (ξ : Spec (CommRingCat.of K) ⟶ U)
    {Y : ℕ → Scheme.{u}} (f : ∀ n, Y n ⟶ U)
    (r : ∀ n, Y (n+1) ⟶ Y n) (hr : ∀ n, r n ≫ f n = f (n+1))

theorem tower_action_one (x : Sections K Ω ξ f r) :
    towerAction K Ω ξ f r (1 : Ω ≃ₐ[K] Ω) x = x := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change specAutomorphism K Ω (1 : Ω ≃ₐ[K] Ω) ≫ (x.1 n).1 = (x.1 n).1
  rw [specAutomorphism_one, Category.id_comp]

theorem tower_action_mul (σ τ : Ω ≃ₐ[K] Ω) (x : Sections K Ω ξ f r) :
    towerAction K Ω ξ f r (σ * τ) x =
      towerAction K Ω ξ f r σ (towerAction K Ω ξ f r τ x) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change specAutomorphism K Ω (σ * τ) ≫ (x.1 n).1 =
    specAutomorphism K Ω σ ≫ (specAutomorphism K Ω τ ≫ (x.1 n).1)
  rw [specAutomorphism_mul, Category.assoc]

theorem pullback_action_one (y : Pullbacks K Ω ξ f r hr) :
    pullbackAction K Ω ξ f r hr (1 : Ω ≃ₐ[K] Ω) y = y := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change specAutomorphism K Ω (1 : Ω ≃ₐ[K] Ω) ≫ (y.1 n).1 = (y.1 n).1
  rw [specAutomorphism_one, Category.id_comp]

theorem pullback_action_mul (σ τ : Ω ≃ₐ[K] Ω) (y : Pullbacks K Ω ξ f r hr) :
    pullbackAction K Ω ξ f r hr (σ * τ) y =
      pullbackAction K Ω ξ f r hr σ (pullbackAction K Ω ξ f r hr τ y) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change specAutomorphism K Ω (σ * τ) ≫ (y.1 n).1 =
    specAutomorphism K Ω σ ≫ (specAutomorphism K Ω τ ≫ (y.1 n).1)
  rw [specAutomorphism_mul, Category.assoc]

def towerMonodromy : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Sections K Ω ξ f r) where
  toFun σ :=
    { toFun := towerAction K Ω ξ f r σ
      invFun := towerAction K Ω ξ f r σ⁻¹
      left_inv := by intro x; rw [← tower_action_mul, inv_mul_cancel, tower_action_one]
      right_inv := by intro x; rw [← tower_action_mul, mul_inv_cancel, tower_action_one] }
  map_one' := by
    apply Equiv.ext
    intro x
    exact tower_action_one K Ω ξ f r x
  map_mul' σ τ := by
    apply Equiv.ext
    intro x
    exact tower_action_mul K Ω ξ f r σ τ x

def pullbackMonodromy : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Pullbacks K Ω ξ f r hr) where
  toFun σ :=
    { toFun := pullbackAction K Ω ξ f r hr σ
      invFun := pullbackAction K Ω ξ f r hr σ⁻¹
      left_inv := by intro y; rw [← pullback_action_mul, inv_mul_cancel, pullback_action_one]
      right_inv := by intro y; rw [← pullback_action_mul, mul_inv_cancel, pullback_action_one] }
  map_one' := by
    apply Equiv.ext
    intro y
    exact pullback_action_one K Ω ξ f r hr y
  map_mul' σ τ := by
    apply Equiv.ext
    intro y
    exact pullback_action_mul K Ω ξ f r hr σ τ y

theorem tower_monodromy_equivariant (σ : Ω ≃ₐ[K] Ω) (x : Sections K Ω ξ f r) :
    towerEquiv K Ω ξ f r hr (towerMonodromy K Ω ξ f r σ x) =
      pullbackMonodromy K Ω ξ f r hr σ (towerEquiv K Ω ξ f r hr x) :=
  tower_equivariant K Ω ξ f r hr σ x

end
end PaperIII.SectionTowerMonodromy
