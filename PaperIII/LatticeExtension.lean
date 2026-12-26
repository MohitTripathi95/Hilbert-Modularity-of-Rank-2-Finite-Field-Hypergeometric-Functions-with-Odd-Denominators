import PaperIII.ArchiveCoefficientLattices
import Mathlib

namespace PaperIII.Revised62
open ArchiveCoefficientLattices
open scoped TensorProduct
noncomputable section

variable {R₀ R E M : Type*} [CommRing R₀] [CommRing R] [Field E]
  [Algebra R₀ R] [Algebra R₀ E] [Algebra R E] [IsScalarTower R₀ R E]
  [AddCommGroup M] [Module R₀ M]

theorem extended_action_commutes (f : M →ₗ[R₀] M) (x : R ⊗[R₀] M) :
    f.baseChange E (integralBaseChangeMap R₀ R E M x) =
      integralBaseChangeMap R₀ R E M (f.baseChange R x) := by
  induction x using TensorProduct.inductionOn with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r m => simp only [integralBaseChangeMap_tmul, LinearMap.baseChange_tmul]

theorem extended_stable (R : Type*) [CommRing R] [Algebra R₀ R]
    [Algebra R E] [IsScalarTower R₀ R E]
    (f : M →ₗ[R₀] M) (x : E ⊗[R₀] M)
    (hx : x ∈ integralBaseChangeLattice R₀ R E M) :
    f.baseChange E x ∈ integralBaseChangeLattice R₀ R E M := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨f.baseChange R y,(extended_action_commutes f y).symm⟩

open ValuativeRel Valued.integer

theorem adic_extended_lattice {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra R₀ 𝒪[E]] [IsScalarTower R₀ 𝒪[E] E]
    [Module.Finite R₀ M] {Γ : Type*} [Group Γ] (ρ : Representation R₀ Γ M) :
    Submodule.IsSpanningLattice E (integralBaseChangeLattice R₀ 𝒪[E] E M) ∧
    ∀ g : Γ, ∀ x ∈ integralBaseChangeLattice R₀ 𝒪[E] E M,
      (ρ g).baseChange E x ∈ integralBaseChangeLattice R₀ 𝒪[E] E M := by
  exact ⟨integral_base_change_full_lattice R₀ 𝒪[E] E M,
    fun g x hx => extended_stable 𝒪[E] (ρ g) x hx⟩

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V]

def scalarHomeo [TopologicalSpace E] [Module E V] [ContinuousSMul E V]
    (a : E) (ha : a ≠ 0) : V ≃ₜ V where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := inv_smul_smul₀ ha x
  right_inv x := smul_inv_smul₀ ha x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

theorem adic_lattice_compact [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ContinuousAdd V]
    [Module 𝒪[E] V] [ContinuousSMul 𝒪[E] V]
    (A : Submodule 𝒪[E] V) (h : A.FG) : IsCompact (A : Set V) :=
  Submodule.isCompact_of_fg h

end
end PaperIII.Revised62
