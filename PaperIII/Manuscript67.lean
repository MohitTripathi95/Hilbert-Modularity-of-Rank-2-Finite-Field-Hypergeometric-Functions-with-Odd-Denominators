import PaperIII.NearTermUnipotent
/-! Manuscript lemma 67, lines 3316–3330. Actual subgroup H of GL2(k),
a nonidentity unipotent (nilpotence of U-1), and an irreducible
characteristic polynomial. The conclusion is absence of nontrivial
invariant submodules after every coefficient extension, expressed
in a single k-rational basis. -/
namespace PaperIII.Manuscript67
open Matrix Polynomial
noncomputable section
variable {k : Type*} [Field k]

theorem nilpotent_matrix_sq_zero (M : Matrix (Fin 2) (Fin 2) k)
    (hn : IsNilpotent M) : M^2 = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn
  have hp : M.charpoly - X^(Fintype.card (Fin 2)) = 0 :=
    isNilpotent_iff_eq_zero.mp h
  have he := sub_eq_zero.mp hp
  rw [Fintype.card_fin] at he
  have hc := Matrix.aeval_self_charpoly M
  rw [he,map_pow,aeval_X] at hc
  exact hc

theorem unipotent_frobenius
    [Fintype k] (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k))
    (U A : Matrix.GeneralLinearGroup (Fin 2) k) (hU : U ∈ H) (hA : A ∈ H)
    (hne : U ≠ 1)
    (hun : IsNilpotent ((U : Matrix (Fin 2) (Fin 2) k)-1))
    (hirr : Irreducible (A : Matrix (Fin 2) (Fin 2) k).charpoly) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k),
      ∀ (E : Type*) [Field E] (f : k →+* E) (W : Submodule E (Fin 2 → E)),
        (∀ g : H, ∀ v ∈ W,
          ((LinearMap.toMatrix b b ((g.1 : Matrix (Fin 2) (Fin 2) k).toLin')).map f) *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  let u : Module.End k (Fin 2 → k) := (U : Matrix (Fin 2) (Fin 2) k).toLin'
  let a : Module.End k (Fin 2 → k) := (A : Matrix (Fin 2) (Fin 2) k).toLin'
  have hu : u ≠ 1 := by
    intro h
    apply hne
    apply Units.ext
    apply Matrix.toLin'.injective
    simpa [u,Matrix.toLin'_one,Module.End.one_eq_id] using h
  have hsq : (u-1)^2 = 0 := by
    have h := congrArg (Matrix.toLin' : Matrix (Fin 2) (Fin 2) k ≃ₗ[k]
      ((Fin 2 → k) →ₗ[k] (Fin 2 → k))) (nilpotent_matrix_sq_zero _ hun)
    simpa only [Matrix.toLin'_pow,map_sub,map_zero,Matrix.toLin'_one,← Module.End.one_eq_id,u] using h
  have ha : Irreducible a.charpoly := by simpa [a] using hirr
  obtain ⟨b,hb⟩ := NearTermUnipotent.unipotent_frobenius_subspace u a hu hsq ha
  refine ⟨b,?_⟩
  intro E _ f W hW
  exact hb E f W (hW ⟨U,hU⟩) (hW ⟨A,hA⟩)
end
end PaperIII.Manuscript67
