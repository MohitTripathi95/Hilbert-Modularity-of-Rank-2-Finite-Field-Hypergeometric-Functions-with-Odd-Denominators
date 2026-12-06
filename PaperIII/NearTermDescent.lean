import PaperIII.NearTermSchur
import PaperIII.LemmaTwists
/-! Lemmas 33/34: construct the scalar character from a pointwise
comparison and prove that it has square one when the quotient has
exponent two. The restricted isomorphism must be transported to the
common basis separately; continuity and coefficient descent are open. -/
namespace PaperIII.NearTermDescent
noncomputable section
variable {K G : Type*} [Field K] [Group G]

theorem scalar_unique (A : Matrix (Fin 2) (Fin 2) K)
    (hA : IsUnit A.det) (a b : K) (h : a • A = b • A) : a = b := by
  have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X*A⁻¹) h
  rw [smul_mul_assoc,smul_mul_assoc,Matrix.mul_nonsing_inv A hA] at he
  have hh := congrFun (congrFun he 0) 0
  simpa using hh

theorem square_one_sign_character (chi : G →* Kˣ)
    (H : Subgroup G) (htriv : ∀ h : H, chi h = 1)
    (hsq : ∀ g : G, g*g ∈ H) :
    ∀ g, chi g = 1 ∨ chi g = -1 := by
  intro g
  have h : chi g * chi g = 1 := by
    rw [← map_mul]
    exact htriv ⟨g*g,hsq g⟩
  have hh : (chi g : K)^2 = 1 := by
    simpa only [Units.val_mul,Units.val_one,pow_two] using congrArg (fun u : Kˣ => (u:K)) h
  rcases sq_eq_one_iff.mp hh with hp | hm
  · exact Or.inl (Units.ext hp)
  · exact Or.inr (Units.ext hm)

theorem square_one_character_trivial_on_kernel_or_quadratic
    (chi delta : G →* Kˣ) (H : Subgroup G)
    (ht : ∀ h : H, chi h = 1) (hd : ∀ h : H, delta h = 1)
    (hsq : ∀ g : G, g*g ∈ H)
    (g₀ : G) (hδ : delta g₀ = -1)
    (hcoset : ∀ g : G, g ∈ H ∨ g₀⁻¹*g ∈ H) :
    chi = 1 ∨ chi = delta := by
  rcases square_one_sign_character chi H ht hsq g₀ with h | h
  · left
    apply MonoidHom.ext
    intro g
    rcases hcoset g with hg | hg
    · exact ht ⟨g,hg⟩
    · have hh := ht ⟨g₀⁻¹*g,hg⟩
      change chi (g₀⁻¹*g) = 1 at hh
      simpa [map_mul,h] using hh
  · right
    apply MonoidHom.ext
    intro g
    rcases hcoset g with hg | hg
    · exact (ht ⟨g,hg⟩).trans (hd ⟨g,hg⟩).symm
    · have hc := ht ⟨g₀⁻¹*g,hg⟩
      have he := hd ⟨g₀⁻¹*g,hg⟩
      change chi (g₀⁻¹*g) = 1 at hc
      change delta (g₀⁻¹*g) = 1 at he
      rw [map_mul,map_inv,h] at hc
      rw [map_mul,map_inv,hδ] at he
      exact mul_left_cancel (hc.trans he.symm)
end
end PaperIII.NearTermDescent
