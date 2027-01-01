import Mathlib
/-! Algebraic prerequisites of lem:automorphic-duality.
Alternating equivalence adapted from the supplied AxiomProver
RepresentationTheory/RankTwoDuality.lean. -/
namespace PaperIII.LemmaDuality
noncomputable section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

def alternatingEquiv (b : Module.Basis (Fin 2) K V) : V ≃ₗ[K] Module.Dual K V where
  toFun v := b.repr v 0 • b.coord 1 - b.repr v 1 • b.coord 0
  invFun f := f (b 1) • b 0 - f (b 0) • b 1
  map_add' v w := by simp [add_smul]; abel
  map_smul' a v := by simp [mul_smul, smul_sub]
  left_inv v := by
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [Module.Basis.coord_apply]
  right_inv f := by
    apply b.ext
    intro i
    fin_cases i <;> simp [Module.Basis.coord_apply]

@[simp] theorem alternatingEquiv_apply (b : Module.Basis (Fin 2) K V) (v w : V) :
    alternatingEquiv b v w = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := rfl

theorem alternatingEquiv_map
    (b : Module.Basis (Fin 2) K V) (f : V →ₗ[K] V) (v w : V) :
    alternatingEquiv b (f v) (f w) =
      (LinearMap.toMatrix b b f).det * alternatingEquiv b v w := by
  have hc (u : V) : b.repr (f u) =
      b.repr u 0 • b.repr (f (b 0)) + b.repr u 1 • b.repr (f (b 1)) := by
    have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
      apply b.repr.injective
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hu]
    simp
  simp only [alternatingEquiv_apply, hc v, hc w, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Matrix.det_fin_two, LinearMap.toMatrix_apply]
  ring

theorem alternatingEquiv_twist_intertwines
    (b : Module.Basis (Fin 2) K V) (rho : Representation K G V) (g : G) (v : V) :
    alternatingEquiv b (rho g v) =
      (LinearMap.toMatrix b b (rho g)).det • rho.dual g (alternatingEquiv b v) := by
  ext w
  have h := alternatingEquiv_map b (rho g) v (rho g⁻¹ w)
  have hi : rho g (rho g⁻¹ w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hi] at h
  exact h

end
end PaperIII.LemmaDuality
