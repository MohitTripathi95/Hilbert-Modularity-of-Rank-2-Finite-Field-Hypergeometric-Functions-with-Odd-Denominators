import PaperIII.RevisedElementaryDescent
import Mathlib.RepresentationTheory.Invariants

/-! Candidate for revised Lemma 2.10. Use the actual conjugation representation
on the restricted intertwiner space, not a postulated quotient action.
The nonzero restricted Hom from common semisimplifications, and promotion
to an isomorphism by irreducibility and dimension, remain separate. -/
namespace PaperIII.RevisedElementaryDescent
noncomputable section

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem actual_hom_quotient_eigenintertwiner
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
    (rho : Representation k G V) (sigma : Representation k G W)
    (hQ : ∀ q : G ⧸ H, q * q = 1)
    (v : Representation.invariants ((sigma.linHom rho).comp H.subtype)) (hv : v ≠ 0) :
    ∃ (f : W →ₗ[k] V) (η : (G ⧸ H) →* kˣ),
      f ≠ 0 ∧ (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ g w, rho g (f w) = (η (QuotientGroup.mk' H g) : k) • f (sigma g w) := by
  classical
  have hinv (q : G ⧸ H) : q⁻¹ = q := by
    calc
      q⁻¹ = q⁻¹ * 1 := (mul_one _).symm
      _ = q⁻¹ * (q * q) := by rw [hQ]
      _ = q := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hc (a b : G ⧸ H) : a * b = b * a := by
    calc
      a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
      _ = b * a := by rw [hinv b, hinv a]
  letI : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hc }
  let r := (sigma.linHom rho).quotientToInvariants H
  obtain ⟨f, η, hf, hη, he⟩ := elementary_abelian_sign_character r hQ v hv
  refine ⟨(f : W →ₗ[k] V), η, ?_, hη, ?_⟩
  · intro hz
    apply hf
    exact Subtype.ext hz
  · intro g w
    have hl := Representation.IntertwiningMap.isIntertwining
      (r.comp (QuotientGroup.mk' H)) (sigma.linHom rho)
      ((sigma.linHom rho).quotientToInvariants_lift H) g f
    change ((r (QuotientGroup.mk' H g) f) : W →ₗ[k] V) =
      (sigma.linHom rho) g (f : W →ₗ[k] V) at hl
    rw [he] at hl
    have hh := congrArg (fun l : W →ₗ[k] V => l (sigma g w)) hl.symm
    change rho g ((f : W →ₗ[k] V) (sigma g⁻¹ (sigma g w))) =
      (η (QuotientGroup.mk' H g) : k) • (f : W →ₗ[k] V) (sigma g w) at hh
    have hs : sigma g⁻¹ (sigma g w) = w := by
      have e := congrArg (fun l : Module.End k W => l w) (map_mul sigma g⁻¹ g)
      rw [inv_mul_cancel, map_one] at e
      exact e.symm
    rw [hs] at hh
    exact hh

/-- Promotion of the actual quotient eigenintertwiner to an equivalence,
using irreducibility only of the upstairs target and equality of finite
dimensions. The nonzero invariant is the remaining input, to be derived
from common restricted semisimplifications. Not a full manuscript certificate. -/
theorem actual_hom_quotient_twist_equiv
    [FiniteDimensional k V] [FiniteDimensional k W]
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
    (rho : Representation k G V) (sigma : Representation k G W)
    [Representation.IsIrreducible rho]
    (hQ : ∀ q : G ⧸ H, q * q = 1)
    (hdim : Module.finrank k W = Module.finrank k V)
    (v : Representation.invariants ((sigma.linHom rho).comp H.subtype)) (hv : v ≠ 0) :
    ∃ (e : W ≃ₗ[k] V) (η : (G ⧸ H) →* kˣ),
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ g w, rho g (e w) = (η (QuotientGroup.mk' H g) : k) • e (sigma g w) := by
  classical
  obtain ⟨f, η, hf, hη, he⟩ :=
    actual_hom_quotient_eigenintertwiner H rho sigma hQ v hv
  let S : Subrepresentation rho :=
    { toSubmodule := f.range
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
        apply LinearMap.mem_range.mpr
        refine ⟨(η (QuotientGroup.mk' H g) : k) • sigma g w, ?_⟩
        rw [map_smul, he g w] }
  have hn : S ≠ ⊥ := by
    intro hb
    apply hf
    apply LinearMap.ext
    intro w
    have hm : f w ∈ S.toSubmodule := LinearMap.mem_range.mpr ⟨w, rfl⟩
    rw [hb] at hm
    exact hm
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hn
  have hs : Function.Surjective f := by
    intro x
    have hm : x ∈ S.toSubmodule := by rw [ht]; trivial
    exact LinearMap.mem_range.mp hm
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hdim).mpr hs
  let e := LinearEquiv.ofBijective f ⟨hi, hs⟩
  exact ⟨e, η, hη, fun g w => he g w⟩

end
end PaperIII.RevisedElementaryDescent
