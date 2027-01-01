import PaperIII.NearTermSchur
import PaperIII.FinalFields
/-! Galois-side exclusion of scalar self twists on a restriction with
irreducible action. Automorphic cyclic base change and cuspidality
theorems remain external mathematical obligations. -/
namespace PaperIII.TrackGBaseChange
noncomputable section
variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

theorem restriction_self_twist_trivial (r : Representation K G V)
    (H : Subgroup G) [Representation.IsIrreducible
      (show Representation K H V from r.comp H.subtype)]
    (chi : G →* Kˣ) (hc : ∀ h : H, chi h.val = 1)
    (T : Module.End K V) (hT : T ≠ 0)
    (ht : ∀ g, T * r g = (chi g : K) • (r g * T)) :
    chi = 1 := by
  let rH : Representation K H V := r.comp H.subtype
  letI : Representation.IsIrreducible rH := inferInstanceAs
    (Representation.IsIrreducible (show Representation K H V from r.comp H.subtype))
  let I : Representation.IntertwiningMap rH rH :=
    ⟨T,fun h => by
      change T * r h.val = r h.val * T
      simpa [hc h] using ht h.val⟩
  obtain ⟨a,ha⟩ := NearTermSchur.schur_scalar rH I
  change T = a • (1 : Module.End K V) at ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hT
    simp [ha,h]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change (chi g : K) = 1
  have h := ht g
  rw [ha,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul] at h
  have hz : (a - (chi g : K)*a) • r g = 0 := by
    rw [sub_smul,h,sub_self]
  have hr : r g ≠ 0 := by
    intro he
    have hmul : r g * r g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    rw [he,zero_mul] at hmul
    exact zero_ne_one hmul
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hr)
  exact mul_right_cancel₀ ha0 (by simpa only [one_mul] using he.symm)

end
end PaperIII.TrackGBaseChange
