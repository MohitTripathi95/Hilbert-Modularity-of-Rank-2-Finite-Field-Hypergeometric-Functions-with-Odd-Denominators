import PaperIII.RevisedCliffordRestriction
import PaperIII.RevisedArbitraryQuotientDescent
import Mathlib.RepresentationTheory.Semisimple

/-! Candidate continuation of revised Lemma 2.10.
The socle argument below reuses the actual normal-subgroup conjugation
proof in RevisedCliffordRestriction, replacing upstairs irreducibility
with generation by simple subrepresentations. No source certificate. -/
namespace PaperIII.RevisedElementaryDescent
open scoped MonoidAlgebra
noncomputable section

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The restriction of an actual finite-dimensional semisimple representation
to a normal subgroup is semisimple. -/
theorem actual_normal_restriction_of_semisimple (H : Subgroup G) [H.Normal]
    (rho : Representation k G V) [FiniteDimensional k V]
    [IsSemisimpleModule k[G] rho.asModule] :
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
  let F : Subrepresentation rho ≃o Submodule k[G] rho.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso
  haveI : IsArtinian k[H] r.asModule :=
    isArtinian_of_tower k (inferInstance : IsArtinian k r.asModule)
  have hAtoms : ∀ T : Subrepresentation rho, IsAtom T → T ≤ U := by
    intro T hT
    let T' : Subrepresentation r :=
      { toSubmodule := T.toSubmodule
        apply_mem_toSubmodule := fun h x hx => T.apply_mem_toSubmodule h.1 hx }
    have hT' : E T' ≠ ⊥ := by
      intro he
      have h' : T' = ⊥ := E.injective (by simpa using he)
      apply hT.1
      apply Subrepresentation.toSubmodule_injective
      change T'.toSubmodule = (⊥ : Subrepresentation r).toSubmodule
      rw [h']
    rcases IsAtomic.eq_bot_or_exists_atom_le (E T') with hb | ⟨Q,hQ,hQT⟩
    · exact (hT' hb).elim
    have hQS : E.symm Q ≤ S := E.symm.monotone (le_sSup hQ)
    have hQT' : E.symm Q ≤ T' := by
      simpa using E.symm.monotone hQT
    have hne : E.symm Q ≠ ⊥ := by
      intro he
      apply hQ.1
      simpa using congrArg E he
    by_contra hle
    have hlt : T ⊓ U < T :=
      lt_iff_le_not_ge.mpr ⟨inf_le_left, fun h => hle (h.trans inf_le_right)⟩
    have hb : T ⊓ U = ⊥ := hT.2 (T ⊓ U) hlt
    apply hne
    apply le_bot_iff.mp
    intro x hx
    have hxT : x ∈ T := hQT' hx
    have hxU : x ∈ U := hQS hx
    have hxTU : x ∈ T ⊓ U := ⟨hxT,hxU⟩
    rw [hb] at hxTU
    exact hxTU
  have htop : F U = ⊤ := by
    apply top_unique
    rw [← IsSemisimpleModule.sSup_simples_eq_top (R := k[G]) (M := rho.asModule)]
    apply sSup_le
    intro Q hQ
    have hQa : IsAtom Q := (isSimpleModule_iff_isAtom).mp hQ
    have hQ' : IsAtom (F.symm Q) := (F.symm.isAtom_iff Q).mpr hQa
    simpa using F.monotone (hAtoms (F.symm Q) hQ')
  have ht : U = ⊤ := F.injective (by simpa using htop)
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

/-- From an actual equivalence of restrictions, derive the dimension and
nonzero Hom hypotheses, then use the already audited arbitrary quotient
twist theorem. The separate Jordan–Hölder-to-equivalence bridge remains. -/
theorem actual_twist_from_restricted_equivalence
    [FiniteDimensional k V] [FiniteDimensional k W]
    (H : Subgroup G) [H.Normal]
    (rho : Representation k G V) (sigma : Representation k G W)
    [Representation.IsIrreducible rho]
    (hQ : ∀ q : G ⧸ H, q * q = 1)
    (a : Representation.Equiv (sigma.comp H.subtype) (rho.comp H.subtype)) :
    ∃ (e : W ≃ₗ[k] V) (η : (G ⧸ H) →* kˣ),
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ g w, rho g (e w) = (η (QuotientGroup.mk' H g) : k) • e (sigma g w) := by
  haveI : Nontrivial V := by
    change Nontrivial rho.asModule
    exact IsSimpleModule.nontrivial k[G] rho.asModule
  obtain ⟨v,hv⟩ := actual_hom_from_common_quotient_subobject H rho sigma
    (rho.comp H.subtype) a.toLinearEquiv.toLinearMap LinearMap.id
    a.toLinearEquiv.surjective (fun _ _ h => h)
    (fun h w => Representation.IntertwiningMap.isIntertwining _ _
      a.toIntertwiningMap h w) (by intros; rfl)
  exact actual_hom_quotient_twist_equiv_arbitrary H rho sigma hQ
    a.toLinearEquiv.finrank_eq v hv

end
end PaperIII.RevisedElementaryDescent
