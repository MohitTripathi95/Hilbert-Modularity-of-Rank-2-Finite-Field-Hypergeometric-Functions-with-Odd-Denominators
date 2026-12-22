import PaperIII.ResidualStalkNaturality
import PaperIII.SectionTowerMonodromy

/-! The inverse tower of actual module-valued etale stalks carries the
section-induced representation. The transition maps are the stalk
functor applied to actual sheaf morphisms, and the limit projections
are equivariant. Identifying this tower with an integral lisse adic
local system, including its topology, is a further correspondence. -/
namespace PaperIII.SectionStalkTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleStalkReduction SectionStalkAction SectionStalkGroup
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local instance stalkModuleLimits (R : Type (u+1)) [CommRing R] :
    HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u+1}
local instance stalkModuleColimits (R : Type (u+1)) [CommRing R] :
    HasColimitsOfSize.{u,u} (ModuleCat.{u+1} R) := by
  let h : HasColimitsOfSize.{u,u} (AddCommGrpCat.{u+1}) := inferInstance
  exact @ModuleCat.hasColimitsOfSize R _ h
local instance bigSiteSheafify (U : Scheme.{u}) (R : Type (u+1)) [CommRing R] :
    HasSheafify (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R) := by infer_instance

variable (U : Scheme.{u}) (K Ω : Type u) [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] (ξ : Spec (CommRingCat.of K) ⟶ U) (R : Type (u+1)) [CommRing R]
local notation "F" => stalk U Ω R (sectionGeometricPoint U K Ω ξ)
variable (S : ℕ → Sheaf (Scheme.etaleTopology.over U) (ModuleCat.{u+1} R))
    (r : ∀ n, S (n+1) ⟶ S n)

abbrev Fiber (n : ℕ) := ↥((F).obj (S n))

def stalkTransition (n : ℕ) : Fiber U K Ω ξ R S (n+1) →ₗ[R] Fiber U K Ω ξ R S n :=
  ((F).map (r n)).hom

def stalkLimit : Submodule R (∀ n, Fiber U K Ω ξ R S n) where
  carrier := {x | ∀ n, stalkTransition U K Ω ξ R S r n (x (n+1)) = x n}
  zero_mem' := by intro n; exact map_zero _
  add_mem' := by
    intro a b ha hb n
    change stalkTransition U K Ω ξ R S r n (a (n+1)+b (n+1)) = a n+b n
    rw [map_add,ha n,hb n]
  smul_mem' := by
    intro a x hx n
    change stalkTransition U K Ω ξ R S r n (a • x (n+1)) = a • x n
    rw [map_smul,hx n]

theorem transition_equivariant (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (x : Fiber U K Ω ξ R S (n+1)) :
    stalkTransition U K Ω ξ R S r n (sectionStalkRepresentation U K Ω ξ R (S (n+1)) σ x) =
      sectionStalkRepresentation U K Ω ξ R (S n) σ
        (stalkTransition U K Ω ξ R S r n x) := by
  have h := sectionStalkEnd_naturality U K Ω ξ R σ (r n)
  have hx := congrArg (fun a : (F).obj (S (n+1)) ⟶ (F).obj (S n) => a.hom x) h
  exact hx.symm

def limitOperator (σ : Ω ≃ₐ[K] Ω) :
    Module.End R (stalkLimit U K Ω ξ R S r) where
  toFun x := ⟨fun n => sectionStalkRepresentation U K Ω ξ R (S n) σ (x.1 n), by
    intro n
    rw [transition_equivariant,x.2 n]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext n
    exact map_add (sectionStalkRepresentation U K Ω ξ R (S n) σ) _ _
  map_smul' := by
    intro a x
    apply Subtype.ext
    funext n
    exact map_smul (sectionStalkRepresentation U K Ω ξ R (S n) σ) _ _

def limitRepresentation :
    Representation R (Ω ≃ₐ[K] Ω) (stalkLimit U K Ω ξ R S r) where
  toFun := limitOperator U K Ω ξ R S r
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change sectionStalkRepresentation U K Ω ξ R (S n) (1 : Ω ≃ₐ[K] Ω) (x.1 n) = x.1 n
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change sectionStalkRepresentation U K Ω ξ R (S n) (σ*τ) (x.1 n) =
      sectionStalkRepresentation U K Ω ξ R (S n) σ
        (sectionStalkRepresentation U K Ω ξ R (S n) τ (x.1 n))
    rw [map_mul]
    rfl

def limitProjection (n : ℕ) :
    stalkLimit U K Ω ξ R S r →ₗ[R] Fiber U K Ω ξ R S n where
  toFun x := x.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem limit_projection_transition (n : ℕ) :
    (stalkTransition U K Ω ξ R S r n).comp (limitProjection U K Ω ξ R S r (n+1)) =
      limitProjection U K Ω ξ R S r n := by
  apply LinearMap.ext
  intro x
  exact x.2 n

theorem limit_projection_equivariant (σ : Ω ≃ₐ[K] Ω) (n : ℕ) :
    (limitProjection U K Ω ξ R S r n).comp (limitRepresentation U K Ω ξ R S r σ) =
      (sectionStalkRepresentation U K Ω ξ R (S n) σ).comp (limitProjection U K Ω ξ R S r n) := by
  apply LinearMap.ext
  intro x
  rfl

end
end PaperIII.SectionStalkTower
