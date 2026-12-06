import PaperIII.NearTermDuality
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Manuscript lemma 11: the determinant line is the actual second
exterior power, not a copy of the coefficient field chosen in advance.
The coordinate determinant equivalence is used only to construct and
prove the canonical tensor pairing. -/
namespace PaperIII.Manuscript11
open scoped TensorProduct
noncomputable section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

def detCoordinate (b : Module.Basis (Fin 2) K V) : (⋀[K]^2 V) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv b.det

theorem detCoordinate_wedge (b : Module.Basis (Fin 2) K V) (v w : V) :
    detCoordinate b (PriorityDuality.wedgePair v w) =
      LemmaDuality.alternatingEquiv b v w := by
  rw [detCoordinate,PriorityDuality.wedgePair,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_apply,Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply,LemmaDuality.alternatingEquiv_apply,mul_comm]

theorem detCoordinate_bijective (b : Module.Basis (Fin 2) K V) :
    Function.Bijective (detCoordinate b) := by
  classical
  let B := b.exteriorPower 2
  letI : FiniteDimensional K (⋀[K]^2 V) := Module.Finite.of_basis B
  have hd : Module.finrank K (⋀[K]^2 V) = 1 := by
    rw [Module.finrank_eq_card_basis B]
    have hcard : Fintype.card (Set.powersetCard (Fin 2) 2) = 1 := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    exact hcard
  have hs : Function.Surjective (detCoordinate b) := by
    intro a
    refine ⟨a • exteriorPower.ιMulti K 2 b,?_⟩
    rw [map_smul,detCoordinate,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      Module.Basis.det_self,smul_eq_mul,mul_one]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hd,CommSemiring.finrank_self])).mpr hs,hs⟩

def detLineEquiv (b : Module.Basis (Fin 2) K V) : (⋀[K]^2 V) ≃ₗ[K] K :=
  LinearEquiv.ofBijective (detCoordinate b) (detCoordinate_bijective b)

def canonicalTensor (b : Module.Basis (Fin 2) K V) :
    V ≃ₗ[K] (Module.Dual K V ⊗[K] (⋀[K]^2 V)) :=
  (LemmaDuality.alternatingEquiv b).trans
    ((TensorProduct.rid K (Module.Dual K V)).symm.trans
      ((detLineEquiv b).symm.lTensor (Module.Dual K V)))

def tensorEval (w : V) : (Module.Dual K V ⊗[K] (⋀[K]^2 V)) →ₗ[K] (⋀[K]^2 V) :=
  (TensorProduct.lid K (⋀[K]^2 V)).toLinearMap.comp
    (TensorProduct.map (Module.Dual.eval K V w) LinearMap.id)

@[simp] theorem tensorEval_tmul (w : V) (f : Module.Dual K V) (z : ⋀[K]^2 V) :
    tensorEval w (f ⊗ₜ[K] z) = f w • z := by
  simp [tensorEval,TensorProduct.map_tmul]

theorem canonicalTensor_eval (b : Module.Basis (Fin 2) K V) (v w : V) :
    tensorEval w (canonicalTensor b v) = PriorityDuality.wedgePair v w := by
  apply (detLineEquiv b).injective
  change detCoordinate b _ = detCoordinate b _
  rw [detCoordinate_wedge]
  change detCoordinate b (tensorEval w
    (LemmaDuality.alternatingEquiv b v ⊗ₜ[K] (detLineEquiv b).symm 1)) = _
  rw [tensorEval_tmul,map_smul]
  have h : detCoordinate b ((detLineEquiv b).symm 1) = 1 :=
    (detLineEquiv b).apply_symm_apply 1
  rw [h,smul_eq_mul,mul_one]

theorem tensorEval_separates (b : Module.Basis (Fin 2) K V)
    (x y : Module.Dual K V ⊗[K] (⋀[K]^2 V))
    (h : ∀ w, tensorEval w x = tensorEval w y) : x = y := by
  obtain ⟨v,rfl⟩ := (canonicalTensor b).surjective x
  obtain ⟨u,rfl⟩ := (canonicalTensor b).surjective y
  congr 1
  apply (LemmaDuality.alternatingEquiv b).injective
  apply LinearMap.ext
  intro w
  have he := h w
  rw [canonicalTensor_eval,canonicalTensor_eval] at he
  simpa only [detCoordinate_wedge] using congrArg (detCoordinate b) he

theorem canonicalTensor_independent (b c : Module.Basis (Fin 2) K V) (v : V) :
    canonicalTensor b v = canonicalTensor c v := by
  apply tensorEval_separates b
  intro w
  rw [canonicalTensor_eval,canonicalTensor_eval]

theorem tensorEval_action (rho : Representation K G V) (g : G) (w : V)
    (x : Module.Dual K V ⊗[K] (⋀[K]^2 V)) :
    tensorEval w (TensorProduct.map (rho.dual g) (exteriorPower.map 2 (rho g)) x) =
    exteriorPower.map 2 (rho g) (tensorEval (rho g⁻¹ w) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f z =>
    rw [TensorProduct.map_tmul,tensorEval_tmul,tensorEval_tmul,map_smul]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem canonicalTensor_intertwines (b : Module.Basis (Fin 2) K V)
    (rho : Representation K G V) (g : G) (v : V) :
    canonicalTensor b (rho g v) =
      TensorProduct.map (rho.dual g) (exteriorPower.map 2 (rho g)) (canonicalTensor b v) := by
  apply tensorEval_separates b
  intro w
  rw [canonicalTensor_eval,tensorEval_action,canonicalTensor_eval,
    PriorityDuality.wedgePair_natural]
  have h : rho g (rho g⁻¹ w) = w := by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [h]

theorem duality_cohomological_twist (b : Module.Basis (Fin 2) K V)
    (rho : Representation K G V) (psi eps : G →* Kˣ)
    (hdet : ∀ g, LinearMap.det (rho g) = (psi g : K) * (eps g : K)⁻¹) :
    ∃ e : V ≃ₗ[K] Module.Dual K V, ∀ g v,
      rho.dual g (e v) = ((psi g : K)⁻¹ * (eps g : K)) • e (rho g v) :=
  ⟨LemmaDuality.alternatingEquiv b,PriorityDuality.dual_cohomological_convention b rho psi eps hdet⟩

end
end PaperIII.Manuscript11
