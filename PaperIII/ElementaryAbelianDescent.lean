import Mathlib

/-! Revised Lemma 2.10: common eigenvector and actual sign character
for a representation of a finite elementary abelian 2-group.
This is the linear-algebra step to apply to the restricted Hom-space;
construction of the quotient action and the irreducibility argument
are separate obligations. Candidate pending compilation. -/
namespace PaperIII.ElementaryAbelianDescent
noncomputable section
variable {K M I : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Commuting involutions have a common sign eigenvector, even in
characteristic two. No algebraic closure or choice of a diagonal basis
is necessary. -/
theorem common_sign_vector_finset
    (A : I → M →ₗ[K] M)
    (hinv : ∀ i x, A i (A i x) = x)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (hne : ∃ x : M, x ≠ 0) (s : Finset I) :
    ∃ x : M, x ≠ 0 ∧ ∀ i ∈ s, A i x = x ∨ A i x = -x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih
    by_cases hn : A a x = -x
    · refine ⟨x, hx, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr hn
      · exact hxs i hi
    · have hsum : x + A a x ≠ 0 := by
        intro h
        exact hn (eq_neg_of_add_eq_zero_right h)
      refine ⟨x + A a x, hsum, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · left
        rw [map_add, hinv, add_comm]
      · rcases hxs i hi with he | he
        · left
          rw [map_add, hcomm i a x, he]
        · right
          rw [map_add, hcomm i a x, he, map_neg, neg_add]

/-- The scalar on the common eigenline is a multiplicative character,
not an independently selected scalar for each group element. -/
theorem elementary_abelian_sign_character
    {Q : Type*} [CommGroup Q] [Fintype Q]
    (r : Representation K Q M) (hsq : ∀ q : Q, q * q = 1)
    (hne : ∃ x : M, x ≠ 0) :
    ∃ (x : M) (χ : Q →* K), x ≠ 0 ∧
      (∀ q, χ q = 1 ∨ χ q = -1) ∧
      ∀ q, r q x = χ q • x := by
  classical
  have hi (q : Q) (v : M) : r q (r q v) = v := by
    change (r q * r q) v = v
    rw [← map_mul, hsq, map_one]
    rfl
  have hc (a b : Q) (v : M) : r a (r b v) = r b (r a v) := by
    change (r a * r b) v = (r b * r a) v
    rw [← map_mul, ← map_mul, mul_comm a b]
  obtain ⟨x, hx, hsign⟩ :=
    common_sign_vector_finset (fun q : Q => r q) hi hc hne Finset.univ
  have hs (q : Q) : ∃ c : K, (c = 1 ∨ c = -1) ∧ r q x = c • x := by
    rcases hsign q (Finset.mem_univ q) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  choose c hsignc he using hs
  have cancel {a b : K} (h : a • x = b • x) : a = b := by
    have hz : (a - b) • x = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)
  let χ : Q →* K :=
    { toFun := c
      map_one' := by
        apply cancel
        rw [← he 1, map_one, one_smul]
        rfl
      map_mul' := by
        intro a b
        apply cancel
        calc
          c (a * b) • x = r (a * b) x := (he _).symm
          _ = r a (r b x) := by rw [map_mul]; rfl
          _ = (c a * c b) • x := by
            rw [he b, map_smul, he a, smul_smul, mul_comm (c b) (c a)] }
  exact ⟨x, χ, hx, hsignc, he⟩

end
end PaperIII.ElementaryAbelianDescent
