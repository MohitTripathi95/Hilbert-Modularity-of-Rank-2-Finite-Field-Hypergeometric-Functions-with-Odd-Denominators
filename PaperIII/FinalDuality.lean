import PaperIII.Manuscript11
/-! Lemma 11, exact source lines 379–403: rearrange the canonical
exterior-square pairing to the inverse determinant line. -/
namespace PaperIII.FinalDuality
open scoped TensorProduct
open Manuscript11
noncomputable section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
abbrev D := ⋀[K]^2 V

def dualLineCoordinate (b : Module.Basis (Fin 2) K V) :
    Module.Dual K (⋀[K]^2 V) ≃ₗ[K] K where
  toFun f := f ((detLineEquiv b).symm 1)
  invFun a := a • detCoordinate b
  map_add' f g := rfl
  map_smul' a f := rfl
  left_inv f := by
    apply LinearMap.ext
    intro z
    have hz : z = detCoordinate b z • (detLineEquiv b).symm 1 := by
      apply (detLineEquiv b).injective
      simp [detLineEquiv]
    change f ((detLineEquiv b).symm 1) * detCoordinate b z = f z
    conv_rhs => rw [hz]
    rw [map_smul,smul_eq_mul,mul_comm]
  right_inv a := by
    change a * detCoordinate b ((detLineEquiv b).symm 1) = a
    have h : detCoordinate b ((detLineEquiv b).symm 1) = 1 :=
      (detLineEquiv b).apply_symm_apply 1
    rw [h,mul_one]

def contract (b : Module.Basis (Fin 2) K V) :
    (V ⊗[K] Module.Dual K (⋀[K]^2 V)) ≃ₗ[K] Module.Dual K V :=
  ((dualLineCoordinate b).lTensor V).trans
    ((TensorProduct.rid K V).trans (LemmaDuality.alternatingEquiv b))

theorem contract_tmul (b : Module.Basis (Fin 2) K V)
    (v w : V) (f : Module.Dual K (⋀[K]^2 V)) :
    contract b (v ⊗ₜ[K] f) w = f (PriorityDuality.wedgePair v w) := by
  change (LemmaDuality.alternatingEquiv b
    (f ((detLineEquiv b).symm 1) • v)) w = _
  rw [map_smul]
  change f ((detLineEquiv b).symm 1) * LemmaDuality.alternatingEquiv b v w = _
  have hz : PriorityDuality.wedgePair v w =
      detCoordinate b (PriorityDuality.wedgePair v w) • (detLineEquiv b).symm 1 := by
    apply (detLineEquiv b).injective
    simp [detLineEquiv]
  rw [hz,map_smul,smul_eq_mul,detCoordinate_wedge,mul_comm]

theorem contract_independent (b c : Module.Basis (Fin 2) K V)
    (x : V ⊗[K] Module.Dual K (⋀[K]^2 V)) : contract b x = contract c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v f => ext w; rw [contract_tmul,contract_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem contract_equivariant (b : Module.Basis (Fin 2) K V)
    (rho : Representation K G V) (g : G)
    (x : V ⊗[K] Module.Dual K (⋀[K]^2 V)) :
    contract b (TensorProduct.map (rho g)
      (exteriorPower.map 2 (rho g⁻¹)).dualMap x) = rho.dual g (contract b x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v f =>
    apply LinearMap.ext
    intro w
    rw [TensorProduct.map_tmul,contract_tmul,LinearMap.dualMap_apply]
    change f (exteriorPower.map 2 (rho g⁻¹)
      (PriorityDuality.wedgePair (rho g v) w)) =
      contract b (v ⊗ₜ[K] f) (rho g⁻¹ w)
    rw [PriorityDuality.wedgePair_natural,contract_tmul]
    have h : rho g⁻¹ (rho g v) = v := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
    rw [h]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem canonical_dual_isomorphism (b : Module.Basis (Fin 2) K V)
    (rho : Representation K G V) :
    ∃ e : Module.Dual K V ≃ₗ[K] (V ⊗[K] Module.Dual K (⋀[K]^2 V)),
      (∀ g f, e (rho.dual g f) = TensorProduct.map (rho g)
        (exteriorPower.map 2 (rho g⁻¹)).dualMap (e f)) ∧
      (∀ c f, e f = (contract c).symm f) := by
  refine ⟨(contract b).symm,?_,?_⟩
  · intro g f
    apply (contract b).injective
    rw [LinearEquiv.apply_symm_apply,contract_equivariant,LinearEquiv.apply_symm_apply]
  · intro c f
    apply (contract c).injective
    rw [LinearEquiv.apply_symm_apply,← contract_independent b c,LinearEquiv.apply_symm_apply]

end
end PaperIII.FinalDuality
