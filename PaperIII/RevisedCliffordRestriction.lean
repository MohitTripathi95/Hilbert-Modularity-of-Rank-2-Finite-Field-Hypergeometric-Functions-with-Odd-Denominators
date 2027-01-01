import PaperIII.RevisedCommonConstituentHom
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Revised Lemma 2.10: Clifford restriction to an actual normal subgroup.
Candidate only until both clean replays and strict audit succeed.
No semisimplicity or irreducibility of the restricted representation assumed. -/
namespace PaperIII.RevisedElementaryDescent
open scoped MonoidAlgebra
noncomputable section

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

private theorem act_mul (rho : Representation k G V) (a b : G) (x : V) :
    rho a (rho b x) = rho (a * b) x := by
  rw [map_mul]
  rfl

private theorem act_inv (rho : Representation k G V) (a : G) (x : V) :
    rho a (rho a⁻¹ x) = x := by
  rw [act_mul, mul_inv_cancel, map_one]
  rfl

/-- Inverse image under the actual G-action preserves H-subrepresentations
by normality. -/
private def conjugateSubrep (H : Subgroup G) [H.Normal]
    (rho : Representation k G V) (g : G)
    (S : Subrepresentation (rho.comp H.subtype)) :
    Subrepresentation (rho.comp H.subtype) where
  toSubmodule := S.toSubmodule.comap (rho g)
  apply_mem_toSubmodule := by
    intro h x hx
    change rho g (rho h.1 x) ∈ S.toSubmodule
    change rho g x ∈ S.toSubmodule at hx
    let h' : H := ⟨g * h.1 * g⁻¹, (inferInstance : H.Normal).conj_mem h.1 h.2 g⟩
    have hm := S.apply_mem_toSubmodule h' hx
    change rho (g * h.1 * g⁻¹) (rho g x) ∈ S.toSubmodule at hm
    rw [act_mul, mul_assoc, inv_mul_cancel, mul_one] at hm
    rwa [act_mul]

/-- Actual conjugation permutes the entire lattice of H-subrepresentations,
so in particular it permutes its simple constituents. -/
def normalSubgroupConjugationOrderIso (H : Subgroup G) [H.Normal]
    (rho : Representation k G V) (g : G) :
    Subrepresentation (rho.comp H.subtype) ≃o
      Subrepresentation (rho.comp H.subtype) where
  toFun := conjugateSubrep H rho g
  invFun := conjugateSubrep H rho g⁻¹
  left_inv S := by
    apply SetLike.ext
    intro x
    change rho g (rho g⁻¹ x) ∈ S.toSubmodule ↔ x ∈ S.toSubmodule
    rw [act_inv]
  right_inv S := by
    apply SetLike.ext
    intro x
    change rho g⁻¹ (rho g x) ∈ S.toSubmodule ↔ x ∈ S.toSubmodule
    simpa only [inv_inv] using
      (show rho g⁻¹ (rho (g⁻¹)⁻¹ x) ∈ S.toSubmodule ↔ x ∈ S.toSubmodule by
        rw [act_inv])
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      have hm : rho g⁻¹ x ∈ conjugateSubrep H rho g A := by
        change rho g (rho g⁻¹ x) ∈ A.toSubmodule
        rwa [act_inv]
      have ht := h hm
      change rho g (rho g⁻¹ x) ∈ B.toSubmodule at ht
      rwa [act_inv] at ht
    · intro h x hx
      exact h hx

/-- Clifford's restriction theorem for a finite-dimensional irreducible
representation: the actual restricted group-algebra module is semisimple.
The proof uses the socle and the genuine normal-subgroup action. -/
theorem actual_normal_restriction_semisimple (H : Subgroup G) [H.Normal]
    (rho : Representation k G V) [FiniteDimensional k V]
    [Representation.IsIrreducible rho] :
    IsSemisimpleModule k[H] (Representation.asModule (rho.comp H.subtype)) := by
  classical
  let r : Representation k H V := rho.comp H.subtype
  let E : Subrepresentation r ≃o Submodule k[H] r.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso
  let A : Set (Submodule k[H] r.asModule) := {P | IsAtom P}
  let P : Submodule k[H] r.asModule := sSup A
  let S : Subrepresentation r := E.symm P
  have stable (g : G) : (normalSubgroupConjugationOrderIso H rho g) S = S := by
    let e := (E.symm.trans (normalSubgroupConjugationOrderIso H rho g)).trans E
    have himage : e '' A = A := by
      ext Q
      constructor
      · rintro ⟨Q', hQ', rfl⟩
        exact (e.isAtom_iff Q').mpr hQ'
      · intro hQ
        refine ⟨e.symm Q, (e.symm.isAtom_iff Q).mpr hQ, e.apply_symm_apply Q⟩
    have he : e P = P := by
      change e (sSup A) = sSup A
      rw [e.map_sSup]
      apply le_antisymm
      · refine iSup_le (fun Q => iSup_le (fun hQ => ?_))
        have hmem : e Q ∈ e '' A := ⟨Q, hQ, rfl⟩
        rw [himage] at hmem
        exact le_sSup hmem
      · apply sSup_le
        intro Q hQ
        have hmem : Q ∈ e '' A := by
          rw [himage]
          exact hQ
        obtain ⟨Q', hQ', rfl⟩ := hmem
        exact le_iSup_of_le Q' (le_iSup_of_le hQ' le_rfl)
    apply E.injective
    change e P = E (E.symm P)
    rw [E.apply_symm_apply]
    exact he
  let U : Subrepresentation rho :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := by
        intro g x hx
        have hx' : x ∈ (normalSubgroupConjugationOrderIso H rho g) S := by
          rw [stable g]
          exact hx
        exact hx' }
  haveI : Nontrivial r.asModule := by
    change Nontrivial V
    exact IsSimpleModule.nontrivial k[G] rho.asModule
  haveI : IsArtinian k[H] r.asModule :=
    isArtinian_of_tower k (inferInstance : IsArtinian k r.asModule)
  obtain ⟨Q, hQ⟩ := IsAtomic.exists_atom (Submodule k[H] r.asModule)
  have hQP : Q ≤ P := le_sSup hQ
  have hP : P ≠ ⊥ := by
    intro h
    exact hQ.1 (le_bot_iff.mp (h ▸ hQP))
  have hU : U ≠ ⊥ := by
    intro h
    have hS : S = ⊥ := by
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = (⊥ : Subrepresentation rho).toSubmodule
      rw [h]
    apply hP
    have hE := congrArg E hS
    simpa [S] using hE
  have ht : U = ⊤ := (eq_bot_or_eq_top U).resolve_left hU
  have hS : S = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule = (⊤ : Subrepresentation rho).toSubmodule
    rw [ht]
  have hPt : P = ⊤ := by
    have hE := congrArg E hS
    simpa [S] using hE
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  change sSup {m : Submodule k[H] r.asModule | IsSimpleModule k[H] m} = ⊤
  simpa only [isSimpleModule_iff_isAtom] using hPt

end
end PaperIII.RevisedElementaryDescent
