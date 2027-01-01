import PaperIII.NearTermSchur
import PaperIII.NearTermDescent

/-! Manuscript lemma 33: construct the character, not merely its
pointwise scalar candidates. The same construction works in odd
residual characteristic for lemma 34. -/
namespace PaperIII.Manuscript33
noncomputable section
variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem rep_ne_zero (rho : Representation K G V) (g : G) : rho g ≠ 0 := by
  intro h
  have he : rho g * rho g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [h,zero_mul] at he
  exact zero_ne_one he

theorem scalar_cancel (rho : Representation K G V) (g : G)
    (a b : K) (h : a • rho g = b • rho g) : a = b := by
  have hz : (a-b) • rho g = 0 := by rw [sub_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (rep_ne_zero rho g))

theorem quadratic_scalar_character
    (rho sigma : Representation K G V)
    (H : Subgroup G) [H.Normal]
    [Representation.IsIrreducible (show Representation K H V from rho.comp H.subtype)]
    (hres : ∀ h : H, rho h = sigma h)
    (delta : G →* Kˣ) (hd : ∀ h : H, delta h = 1)
    (hsq : ∀ g : G, g*g ∈ H)
    (g₀ : G) (hδ : delta g₀ = -1)
    (hcoset : ∀ g : G, g ∈ H ∨ g₀⁻¹*g ∈ H) :
    ∃ chi : G →* Kˣ, (chi = 1 ∨ chi = delta) ∧
      ∀ g, rho g = (chi g : K) • sigma g := by
  classical
  let a : G → K := fun g => (NearTermSchur.conjugate_intertwiner_scalar rho sigma H hres g).choose
  have ha (g : G) : rho g = a g • sigma g :=
    (NearTermSchur.conjugate_intertwiner_scalar rho sigma H hres g).choose_spec
  have hn (g : G) : a g ≠ 0 := by
    intro hz
    apply rep_ne_zero rho g
    rw [ha,hz,zero_smul]
  have htriv (h : H) : a h = 1 := by
    apply scalar_cancel sigma h
    rw [← ha,one_smul,hres]
  have hone : a 1 = 1 := htriv ⟨1,H.one_mem⟩
  have hmul (g h : G) : a (g*h) = a g * a h := by
    apply scalar_cancel sigma (g*h)
    rw [← ha,map_mul,ha g,ha h,map_mul]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (a h) (a g)]
  let chi : G →* Kˣ :=
    { toFun := fun g => Units.mk0 (a g) (hn g)
      map_one' := Units.ext hone
      map_mul' := fun g h => Units.ext (hmul g h) }
  refine ⟨chi,?_,ha⟩
  exact NearTermDescent.square_one_character_trivial_on_kernel_or_quadratic
    chi delta H (fun h => Units.ext (htriv h)) hd hsq g₀ hδ hcoset

def transported (e : V ≃ₗ[K] V) (sigma : Representation K G V) : Representation K G V where
  toFun g := e.toLinearMap * sigma g * e.symm.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro v
    simp [Module.End.mul_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp [Module.End.mul_apply,map_mul]

theorem quadratic_descent
    (rho sigma : Representation K G V)
    (H : Subgroup G) [H.Normal]
    [Representation.IsIrreducible (show Representation K H V from rho.comp H.subtype)]
    (e : V ≃ₗ[K] V) (he : ∀ h : H, ∀ v, e (sigma h v) = rho h (e v))
    (delta : G →* Kˣ) (hd : ∀ h : H, delta h = 1)
    (hsq : ∀ g : G, g*g ∈ H) (g₀ : G) (hδ : delta g₀ = -1)
    (hcoset : ∀ g : G, g ∈ H ∨ g₀⁻¹*g ∈ H) :
    ∃ chi : G →* Kˣ, (chi = 1 ∨ chi = delta) ∧
      ∀ g v, rho g (e v) = (chi g : K) • e (sigma g v) := by
  have hr (h : H) : rho h = transported e sigma h := by
    apply LinearMap.ext
    intro v
    change rho h v = e (sigma h (e.symm v))
    rw [he,e.apply_symm_apply]
  obtain ⟨chi,hchi,hact⟩ := quadratic_scalar_character rho (transported e sigma)
    H hr delta hd hsq g₀ hδ hcoset
  refine ⟨chi,hchi,?_⟩
  intro g v
  rw [hact g]
  change (chi g : K) • e (sigma g (e.symm (e v))) = _
  rw [e.symm_apply_apply]

end
end PaperIII.Manuscript33
