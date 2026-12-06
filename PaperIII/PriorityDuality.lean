import PaperIII.LemmaDuality
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Source lemma 11, lem:automorphic-duality, lines 379–403.
The canonical exterior-square pairing is independent of a basis. We
also give the actual equivariant inverse-determinant formula and the
cohomological determinant convention. The final identification with
a tensor product of the canonical determinant line still needs review. -/
namespace PaperIII.PriorityDuality
open scoped BigOperators
noncomputable section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

def wedgePair (v w : V) : ⋀[K]^2 V :=
  exteriorPower.ιMulti K 2 ![v,w]

theorem wedgePair_natural (f : V →ₗ[K] V) (v w : V) :
    exteriorPower.map 2 f (wedgePair v w) = wedgePair (f v) (f w) := by
  unfold wedgePair
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem wedgePair_self (v : V) : wedgePair (K := K) v v = 0 := by
  unfold wedgePair
  exact (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1)
    (by rfl) (by decide)

theorem alternating_dual_inverse_det
    (b : Module.Basis (Fin 2) K V) (rho : Representation K G V)
    (g : G) (v : V) :
    rho.dual g (LemmaDuality.alternatingEquiv b v) =
      (LinearMap.det (rho g))⁻¹ • LemmaDuality.alternatingEquiv b (rho g v) := by
  have h := LemmaDuality.alternatingEquiv_twist_intertwines b rho g v
  rw [LinearMap.det_toMatrix] at h
  have hd : LinearMap.det (rho g) ≠ 0 := by
    intro hz
    have hmul : rho g * rho g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hdet := congrArg (fun f : Module.End K V => LinearMap.det f) hmul
    rw [map_mul, map_one, hz, zero_mul] at hdet
    exact zero_ne_one hdet
  rw [h, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- The cohomological determinant convention gives precisely the
cyclotomic factor in the dual action; no finite-order-only assertion. -/
theorem dual_cohomological_convention
    (b : Module.Basis (Fin 2) K V) (rho : Representation K G V)
    (psi eps : G →* Kˣ)
    (hdet : ∀ g, LinearMap.det (rho g) = (psi g : K)*(eps g : K)⁻¹)
    (g : G) (v : V) :
    rho.dual g (LemmaDuality.alternatingEquiv b v) =
      ((psi g : K)⁻¹ * (eps g : K)) •
        LemmaDuality.alternatingEquiv b (rho g v) := by
  rw [alternating_dual_inverse_det, hdet, mul_inv_rev, inv_inv, mul_comm]

end
end PaperIII.PriorityDuality
