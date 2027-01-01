import PaperIII.RevisedActualHomDescent

/-! Revised Lemma 2.10: actual common simple quotient/subobject bridge.
The Clifford restriction and Jordan–Hölder identification must still
produce these maps from the manuscript hypotheses. This is not a certificate. -/
namespace PaperIII.RevisedElementaryDescent
noncomputable section

variable {k G V W T : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup T] [Module k T] [Nontrivial T]

/-- A common nonzero quotient of the restricted source and subobject of the
restricted target gives an actual nonzero invariant in the Hom space. -/
theorem actual_hom_from_common_quotient_subobject
    (H : Subgroup G) (rho : Representation k G V)
    (sigma : Representation k G W) (tau : Representation k H T)
    (p : W →ₗ[k] T) (j : T →ₗ[k] V)
    (hp : Function.Surjective p) (hj : Function.Injective j)
    (hpH : ∀ h : H, ∀ w, p (sigma h.1 w) = tau h (p w))
    (hjH : ∀ h : H, ∀ t, rho h.1 (j t) = j (tau h t)) :
    ∃ v : Representation.invariants ((sigma.linHom rho).comp H.subtype), v ≠ 0 := by
  let f : W →ₗ[k] V := j.comp p
  have hf : f ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨w, hw⟩ := hp t
    have he := congrArg (fun l : W →ₗ[k] V => l w) hz
    change j (p w) = 0 at he
    rw [hw] at he
    apply ht
    apply hj
    simpa using he
  have hinv : f ∈ Representation.invariants ((sigma.linHom rho).comp H.subtype) := by
    intro h
    apply LinearMap.ext
    intro w
    change rho h.1 (j (p (sigma (h.1)⁻¹ w))) = j (p w)
    rw [hjH, ← hpH]
    have he := congrArg (fun l : Module.End k W => l w) (map_mul sigma h.1 (h.1)⁻¹)
    rw [mul_inv_cancel, map_one] at he
    change w = sigma h.1 (sigma (h.1)⁻¹ w) at he
    rw [← he]
  exact ⟨⟨f, hinv⟩, fun hz => hf (congrArg Subtype.val hz)⟩

end
end PaperIII.RevisedElementaryDescent
