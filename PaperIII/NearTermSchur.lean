import Mathlib
/-! Lemmas 33 and 34: Schur's lemma for the restricted action in any
algebraically closed coefficient field, and the quotient character
construction. No characteristic-zero-only Schur input is used. -/
namespace PaperIII.NearTermSchur
noncomputable section
variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem schur_scalar (rho : Representation K G V) [rho.IsIrreducible]
    (T : Representation.IntertwiningMap rho rho) :
    ∃ a : K, T.toLinearMap = a • (1 : Module.End K V) := by
  obtain ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := rho)).surjective T
  exact ⟨a,(congrArg (fun f : Representation.IntertwiningMap rho rho => f.toLinearMap) ha).symm⟩

theorem conjugate_intertwiner_scalar (rho sigma : Representation K G V)
    (H : Subgroup G) [hH : H.Normal]
    [Representation.IsIrreducible (show Representation K H V from rho.comp H.subtype)]
    (hres : ∀ h : H, rho h = sigma h) (g : G) :
    ∃ a : K, rho g = a • sigma g := by
  let T : Module.End K V := rho g * sigma g⁻¹
  have hcomm (h : H) : T * rho h = rho h * T := by
    let x : H := ⟨g⁻¹ * (h:G) * g, by simpa only [inv_inv] using hH.conj_mem (h:G) h.property g⁻¹⟩
    have hx : g⁻¹ * (h:G) = (x:G) * g⁻¹ := by dsimp [x]; group
    have hy : g * (x:G) = (h:G)*g := by dsimp [x]; group
    calc
      _ = rho g * (sigma g⁻¹ * sigma h) := by rw [hres h,mul_assoc]
      _ = rho g * (sigma x * sigma g⁻¹) := by rw [← map_mul,hx,map_mul]
      _ = (rho g * rho x) * sigma g⁻¹ := by rw [← hres x,← mul_assoc]
      _ = _ := by rw [← rho.map_mul,hy,rho.map_mul]; simp [T,mul_assoc]
  let rhoH : Representation K H V := rho.comp H.subtype
  letI : Representation.IsIrreducible rhoH := inferInstanceAs
    (Representation.IsIrreducible (show Representation K H V from rho.comp H.subtype))
  let TI : Representation.IntertwiningMap rhoH rhoH :=
    ⟨T,fun h => hcomm h⟩
  obtain ⟨a,ha⟩ := schur_scalar rhoH TI
  refine ⟨a,?_⟩
  change T = a • (1 : Module.End K V) at ha
  calc
    rho g = T * sigma g := by simp [T,mul_assoc,← map_mul]
    _ = _ := by rw [ha,smul_mul_assoc,one_mul]
end
end PaperIII.NearTermSchur
