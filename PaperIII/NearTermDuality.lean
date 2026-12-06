import PaperIII.PriorityDuality
/-! Lemma 11: actual linear equivalence with the scalar determinant twist.
A chosen determinant-line generator is used for coordinates; canonical
tensor-line independence is still a separate obligation. -/
namespace PaperIII.NearTermDuality
noncomputable section
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

def determinantCharacter (rho : Representation K G V) : G →* Kˣ where
  toFun g := ⟨LinearMap.det (rho g), LinearMap.det (rho g⁻¹),
    by rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one],
    by rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' g h := by apply Units.ext; simp [map_mul]

def scalarTwist (chi : G →* Kˣ) (rho : Representation K G V) : Representation K G V where
  toFun g := (chi g : K) • rho g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul,smul_smul]
    rw [mul_comm (chi g : K) (chi h : K)]

theorem inverse_det_intertwiner (b : Module.Basis (Fin 2) K V)
    (rho : Representation K G V) :
    ∃ e : V ≃ₗ[K] Module.Dual K V, ∀ g v,
      e (scalarTwist (determinantCharacter rho)⁻¹ rho g v) = rho.dual g (e v) := by
  refine ⟨LemmaDuality.alternatingEquiv b,?_⟩
  intro g v
  rw [PriorityDuality.alternating_dual_inverse_det]
  have hd : LinearMap.det (rho g⁻¹) = (LinearMap.det (rho g))⁻¹ := by
    have h : LinearMap.det (rho g) * LinearMap.det (rho g⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    have hn : LinearMap.det (rho g) ≠ 0 := by
      intro hzero
      rw [hzero,zero_mul] at h
      exact zero_ne_one h
    apply (mul_left_cancel₀ hn)
    rw [h,mul_inv_cancel₀ hn]
  simp [scalarTwist,determinantCharacter,MonoidHom.inv_apply,hd]
end
end PaperIII.NearTermDuality
