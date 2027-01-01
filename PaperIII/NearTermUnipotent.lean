import PaperIII.PriorityUnipotent
/-! Lemma 67: complete the invariant-subspace conclusion over every
coefficient extension, in a rational basis. -/
namespace PaperIII.NearTermUnipotent
open Matrix
noncomputable section
variable {k : Type*} [Field k]

theorem rankTwo_invariant_submodule_trivial {E : Type*} [Field E]
    (f : k →+* E) (A : Matrix (Fin 2) (Fin 2) k)
    (hi : Irreducible A.charpoly) (W : Submodule E (Fin 2 → E))
    (hU : ∀ v ∈ W, (LemmaMonodromy.U0 : Matrix (Fin 2) (Fin 2) E) *ᵥ v ∈ W)
    (hA : ∀ v ∈ W, (A.map f) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra! hh
    apply h
    apply le_antisymm ?_ bot_le
    intro v hv
    rw [hh v hv]
    exact Submodule.zero_mem _
  obtain ⟨v,hv,hvne⟩ := hex
  let e₀ : Fin 2 → E := ![1,0]
  let e₁ : Fin 2 → E := ![0,1]
  have he₀ : e₀ ∈ W := by
    by_cases hz : v 1 = 0
    · have hn : v 0 ≠ 0 := by
        intro h0
        apply hvne
        ext i
        fin_cases i <;> simp [h0,hz]
      have hh := W.smul_mem (v 0)⁻¹ hv
      convert hh using 1
      ext i
      fin_cases i <;> simp [e₀,hz,hn]
    · have hh := W.smul_mem (v 1)⁻¹ (W.sub_mem (hU v hv) hv)
      convert hh using 1
      ext i
      fin_cases i <;> simp [e₀,LemmaMonodromy.U0,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz,Pi.sub_apply,vecHead,vecTail,add_comm]
  have h10 : f (A 1 0) ≠ 0 := (map_ne_zero f).mpr
    (PriorityUnipotent.irreducible_charpoly_lower_left A hi)
  have he₁ : e₁ ∈ W := by
    have hh := W.smul_mem (f (A 1 0))⁻¹
      (W.sub_mem (hA e₀ he₀) (W.smul_mem (f (A 0 0)) he₀))
    convert hh using 1
    ext i
    fin_cases i <;> simp [e₀,e₁,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h10,Pi.sub_apply,vecHead,vecTail]
  apply le_antisymm le_top
  intro x _
  have hh := W.add_mem (W.smul_mem (x 0) he₀) (W.smul_mem (x 1) he₁)
  convert hh using 1
  ext i
  fin_cases i <;> simp [e₀,e₁]

theorem unipotent_frobenius_subspace
    (U A : Module.End k (Fin 2 → k)) (hne : U ≠ 1) (hu : (U-1)^2 = 0)
    (hi : Irreducible A.charpoly) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k),
      ∀ (E : Type*) [Field E] (f : k →+* E) (W : Submodule E (Fin 2 → E)),
        (∀ v ∈ W, ((LinearMap.toMatrix b b U).map f) *ᵥ v ∈ W) →
        (∀ v ∈ W, ((LinearMap.toMatrix b b A).map f) *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  obtain ⟨b,hb⟩ := PriorityUnipotent.rational_unipotent_normal_basis U hne hu
  refine ⟨b,?_⟩
  intro E _ f W hU hA
  rw [hb,(LemmaMonodromy.coefficient_map f (0:k)).1] at hU
  exact rankTwo_invariant_submodule_trivial f _ (by simpa only [LinearMap.charpoly_toMatrix] using hi) W hU hA
end
end PaperIII.NearTermUnipotent
