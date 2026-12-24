import PaperIII.RevisedArbitraryFamilySign
import PaperIII.RevisedActualHomDescent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Candidate for revised Lemma 2.10: remove quotient finiteness from the
actual restricted Hom action and the irreducible-target twist equivalence.
Reuse the verified finite-quotient character and intertwiner proof bodies
with the arbitrary-family eigenvector construction. The common
semisimplification-to-Hom bridge remains separate. Not a certificate. -/
namespace PaperIII.RevisedElementaryDescent
noncomputable section

section Character
variable {k V Q : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [CommGroup Q]

theorem elementary_abelian_sign_character_arbitrary (r : Representation k Q V)
    (hQ : ∀ q : Q, q*q = 1) (v : V) (hv : v ≠ 0) :
    ∃ (x : V) (η : Q →* kˣ), x ≠ 0 ∧
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ q, r q x = (η q : k) • x := by
  classical
  have hs (q : Q) (x : V) : r q (r q x) = x := by
    have he := congrArg (fun f : Module.End k V => f x) (map_mul r q q)
    rw [hQ q,map_one] at he
    exact he.symm
  have hc (q q' : Q) (x : V) : r q (r q' x) = r q' (r q x) := by
    have h₁ := congrArg (fun f : Module.End k V => f x) (map_mul r q q')
    have h₂ := congrArg (fun f : Module.End k V => f x) (map_mul r q' q)
    rw [mul_comm q q'] at h₁
    exact h₁.symm.trans h₂
  obtain ⟨x,hx,hxq⟩ := simultaneous_sign_vector_arbitrary_family r hs hc v hv
  let e : Q → kˣ := fun q => if r q x = x then 1 else -1
  have he (q : Q) : r q x = (e q : k) • x := by
    rcases hxq q with h | h
    · simp [e,h]
    · by_cases h' : r q x = x
      · simp [e,h']
      · rw [show e q = -1 by simp only [e, if_neg h']]
        simpa using h
  let η : Q →* kˣ :=
    { toFun := e
      map_one' := by
        apply Units.ext
        apply smul_left_injective (R := k) hx
        change (e 1 : k) • x = (1 : k) • x
        rw [← he 1]
        simp
      map_mul' := by
        intro a b
        apply Units.ext
        apply smul_left_injective (R := k) hx
        change (e (a*b) : k) • x = ((e a : k) * (e b : k)) • x
        rw [← he (a*b), map_mul]
        change r a (r b x) = ((e a : k) * (e b : k)) • x
        rw [he b,map_smul,he a,smul_smul,mul_comm] }
  refine ⟨x,η,hx,?_,he⟩
  intro q
  change e q = 1 ∨ e q = -1
  by_cases h : r q x = x <;> simp [e,h]

end Character

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem actual_hom_quotient_eigenintertwiner_arbitrary
    [FiniteDimensional k V] [FiniteDimensional k W]
    (H : Subgroup G) [H.Normal]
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
  obtain ⟨f, η, hf, hη, he⟩ := elementary_abelian_sign_character_arbitrary r hQ v hv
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
theorem actual_hom_quotient_twist_equiv_arbitrary
    [FiniteDimensional k V] [FiniteDimensional k W]
    (H : Subgroup G) [H.Normal]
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
    actual_hom_quotient_eigenintertwiner_arbitrary H rho sigma hQ v hv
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
