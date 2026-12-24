import PaperIII.RevisedCliffordRestriction

/-! Candidate for removing quotient finiteness in revised Lemma 2.10.
No finite indexing set, characteristic restriction, or eigenvalue field
extension is needed for commuting involutions on a finite-dimensional space.
Do not integrate before both strict clean replays. -/
namespace PaperIII.RevisedElementaryDescent
noncomputable section

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- A minimal nonzero common stable submodule gives a common sign
eigenvector, even when the family of involutions is infinite. -/
theorem simultaneous_sign_vector_arbitrary_family
    (A : I → Module.End k V)
    (hsq : ∀ i x, A i (A i x) = x)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (v : V) (hv : v ≠ 0) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, A i x = x ∨ A i x = -x := by
  classical
  let C : Set (Submodule k V) :=
    {P | P ≠ ⊥ ∧ ∀ i x, x ∈ P → A i x ∈ P}
  have ht : (⊤ : Submodule k V) ∈ C := by
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨v, by simp, hv⟩, ?_⟩
    intro i x hx
    simp
  obtain ⟨P, hP, hmin⟩ := IsArtinian.set_has_minimal C ⟨⊤, ht⟩
  change P ≠ ⊥ ∧ (∀ i x, x ∈ P → A i x ∈ P) at hP
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff P).1 hP.1
  refine ⟨x, hx0, ?_⟩
  intro i
  by_cases hz : x + A i x = 0
  · right
    calc
      A i x = (x + A i x) - x := by abel
      _ = -x := by rw [hz, zero_sub]
  · left
    let Q : Submodule k V :=
      { carrier := {z | z ∈ P ∧ A i z = z}
        zero_mem' := ⟨P.zero_mem, map_zero _⟩
        add_mem' := by
          intro a b ha hb
          change a ∈ P ∧ A i a = a at ha
          change b ∈ P ∧ A i b = b at hb
          exact ⟨P.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
        smul_mem' := by
          intro c a ha
          change a ∈ P ∧ A i a = a at ha
          exact ⟨P.smul_mem c ha.1, by rw [map_smul, ha.2]⟩ }
    have hy : x + A i x ∈ Q := by
      change x + A i x ∈ P ∧ A i (x + A i x) = x + A i x
      exact ⟨P.add_mem hx (hP.2 i x hx), by rw [map_add, hsq, add_comm]⟩
    have hQC : Q ∈ C := by
      refine ⟨(Submodule.ne_bot_iff Q).2 ⟨_, hy, hz⟩, ?_⟩
      intro j z hz'
      change z ∈ P ∧ A i z = z at hz'
      change A j z ∈ P ∧ A i (A j z) = A j z
      exact ⟨hP.2 j z hz'.1, by rw [hcomm i j, hz'.2]⟩
    have hQP : Q ≤ P := by
      intro z h
      exact h.1
    have hPQ : P ≤ Q := by
      by_contra hn
      exact hmin Q hQC (lt_iff_le_not_ge.mpr ⟨hQP, hn⟩)
    have hxQ : x ∈ Q := hPQ hx
    exact hxQ.2

end
end PaperIII.RevisedElementaryDescent
