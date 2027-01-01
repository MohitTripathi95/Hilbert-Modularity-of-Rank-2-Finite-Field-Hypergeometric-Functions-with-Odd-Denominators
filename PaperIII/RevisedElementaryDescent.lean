import PaperIII.FinalResidualDescent
import Mathlib.RepresentationTheory.Intertwining

/-! Revised Lemma 2.10: common sign eigenvectors for a finite family of
commuting involutions. No absolute irreducibility of the restriction
is assumed in this linear-algebra component. The Hom-space quotient
action and its nonvanishing are the remaining descent obligations. -/
namespace PaperIII.RevisedElementaryDescent
noncomputable section
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem simultaneous_sign_vector (A : I → Module.End k V)
    (hsq : ∀ i x, A i (A i x) = x)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (s : Finset I) (v : V) (hv : v ≠ 0) :
    ∃ x : V, x ≠ 0 ∧ ∀ i ∈ s, A i x = x ∨ A i x = -x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx,hvec⟩ := ih
    by_cases hz : x + A a x = 0
    · refine ⟨x,hx,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · right
        calc
          A i x = (x + A i x) - x := by abel
          _ = -x := by rw [hz,zero_sub]
      · exact hvec i hi
    · refine ⟨x + A a x,hz,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · left
        rw [map_add,hsq,add_comm]
      · rcases hvec i hi with he | he
        · left
          rw [map_add,hcomm i a x,he]
        · right
          rw [map_add,hcomm i a x,he,map_neg]
          abel

variable {Q : Type*} [CommGroup Q] [Fintype Q]

theorem elementary_abelian_sign_vector (r : Representation k Q V)
    (hQ : ∀ q : Q, q*q = 1) (v : V) (hv : v ≠ 0) :
    ∃ x : V, x ≠ 0 ∧ ∀ q, r q x = x ∨ r q x = -x := by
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
  obtain ⟨x,hx,h⟩ := simultaneous_sign_vector r hs hc Finset.univ v hv
  exact ⟨x,hx,fun q => h q (Finset.mem_univ q)⟩

/-- Turning a nonzero common eigenvector into a single quotient character:
the character's multiplicativity is derived, not assumed. -/
theorem elementary_abelian_sign_character (r : Representation k Q V)
    (hQ : ∀ q : Q, q*q = 1) (v : V) (hv : v ≠ 0) :
    ∃ (x : V) (η : Q →* kˣ), x ≠ 0 ∧
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ q, r q x = (η q : k) • x := by
  classical
  obtain ⟨x,hx,hxq⟩ := elementary_abelian_sign_vector r hQ v hv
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

end
end PaperIII.RevisedElementaryDescent
