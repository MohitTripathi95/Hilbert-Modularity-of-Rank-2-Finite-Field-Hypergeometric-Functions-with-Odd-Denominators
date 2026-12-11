import PaperIII.ManuscriptFields
/-! Lemma 35: an actual finite tower of intermediate fields, constructed
by induction on degree. At each step take the fixed field of a nontrivial
cyclic subgroup of the Galois group. -/
namespace PaperIII.FinalFields
open IntermediateField
universe u
noncomputable section

inductive CyclicTower (A : Type u) [Field A] :
    (B : Type u) → [Field B] → [Algebra A B] → Prop
  | base (B : Type u) [Field B] [Algebra A B]
      (h : Module.finrank A B = 1) : CyclicTower A B
  | step (B : Type u) [Field B] [Algebra A B]
      (C : IntermediateField A B) (hgal : IsGalois C B)
      (hcyc : IsCyclic (B ≃ₐ[C] B)) (prev : CyclicTower A C) :
      CyclicTower A B

theorem cyclic_tower_aux (A : Type u) [Field A] (n : ℕ) :
    ∀ (B : Type u) [Field B] [Algebra A B] [FiniteDimensional A B]
      [IsAbelianGalois A B], Module.finrank A B = n → CyclicTower A B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ _ _ hn
    by_cases h : n = 1
    · exact CyclicTower.base B (hn.trans h)
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    have hex : ∃ s : B ≃ₐ[A] B, s ≠ 1 := by
      by_contra! hnone
      letI : Subsingleton (B ≃ₐ[A] B) := ⟨fun x y => (hnone x).trans (hnone y).symm⟩
      have hc : Nat.card (B ≃ₐ[A] B) = 1 := Nat.card_unique
      rw [IsGalois.card_aut_eq_finrank,hn] at hc
      exact h hc
    obtain ⟨s,hs⟩ := hex
    let H : Subgroup (B ≃ₐ[A] B) := Subgroup.zpowers s
    let C : IntermediateField A B := IntermediateField.fixedField H
    have hC : 1 < Module.finrank C B := by
      rw [IntermediateField.finrank_fixedField_eq_card]
      change 1 < Nat.card (Subgroup.zpowers s)
      rw [Nat.card_zpowers]
      have hp := orderOf_pos s
      have hne : orderOf s ≠ 1 := fun he => hs (orderOf_eq_one_iff.mp he)
      omega
    have hmul := Module.finrank_mul_finrank A C B
    have hposC : 0 < Module.finrank A C := Module.finrank_pos
    have hlt : Module.finrank A C < n := by
      rw [← hn,← hmul]
      nlinarith
    have hcyc : IsCyclic (B ≃ₐ[C] B) :=
      (IntermediateField.subgroupEquivAlgEquiv H).isCyclic.mp inferInstance
    exact CyclicTower.step B C inferInstance hcyc (ih _ hlt C rfl)

theorem finite_abelian_cyclic_tower (A B : Type u) [Field A] [Field B] [Algebra A B]
    [FiniteDimensional A B] [IsAbelianGalois A B] : CyclicTower A B :=
  cyclic_tower_aux A (Module.finrank A B) B rfl

theorem actual_real_abelian (N : ℕ) [NeZero N] :
    IsAbelianGalois ℚ (ManuscriptFields.real N) := by
  letI : IsAbelianGalois ℚ (ManuscriptFields.full N) := ManuscriptFields.cyclotomic_abelian N
  exact IsAbelianGalois.of_algHom
    (IntermediateField.inclusion (ManuscriptFields.real_le_full N))

theorem actual_real_edge (M N : ℕ) [NeZero M] [NeZero N] (hd : M ∣ N) :
    letI : Algebra (ManuscriptFields.real M) (ManuscriptFields.real N) :=
      (IntermediateField.inclusion (ManuscriptFields.real_divisor_inclusion M N hd)).toRingHom.toAlgebra
    FiniteDimensional (ManuscriptFields.real M) (ManuscriptFields.real N) ∧
      IsAbelianGalois (ManuscriptFields.real M) (ManuscriptFields.real N) ∧
      CyclicTower (ManuscriptFields.real M) (ManuscriptFields.real N) := by
  let i := IntermediateField.inclusion (ManuscriptFields.real_divisor_inclusion M N hd)
  letI : Algebra (ManuscriptFields.real M) (ManuscriptFields.real N) := i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (ManuscriptFields.real M) (ManuscriptFields.real N) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  letI : IsAbelianGalois ℚ (ManuscriptFields.real N) := actual_real_abelian N
  letI : IsAbelianGalois (ManuscriptFields.real M) (ManuscriptFields.real N) :=
    IsAbelianGalois.tower_top ℚ _ _
  letI : FiniteDimensional (ManuscriptFields.real M) (ManuscriptFields.real N) :=
    FiniteDimensional.right ℚ (ManuscriptFields.real M) (ManuscriptFields.real N)
  exact ⟨inferInstance,inferInstance,finite_abelian_cyclic_tower _ _⟩

end
end PaperIII.FinalFields
