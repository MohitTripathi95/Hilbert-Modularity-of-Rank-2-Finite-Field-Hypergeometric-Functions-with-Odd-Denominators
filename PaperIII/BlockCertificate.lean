import PaperIII.GeneralBlock

/-! Completion of the parameter-transport prerequisites for lem:generalblock.
All results use the pinned Mathlib arithmetic library. -/
namespace PaperIII
set_option autoImplicit false

/-- For a complete block L coprime to d, the transported primitive
numerator is the unique representative strictly between 0 and d. -/
theorem existsUnique_transported_numerator (L d m : ℕ)
    (hd : 1 < d) (hL : L.Coprime d)
    (hm : m.Coprime (L*d)) :
    ∃! b : ℕ, (0 < b ∧ b < d) ∧ m % d = (L*b) % d := by
  obtain ⟨b, hb, he⟩ := Nat.exists_mul_mod_eq_of_coprime m hL (by omega : d ≠ 0)
  have hp := edge_coprime L d m b hm he.symm
  have hbpos : 0 < b := by
    by_contra h
    have hz : b = 0 := by omega
    subst b
    have heq : d = 1 := by simpa [Nat.Coprime] using hp
    omega
  refine ⟨b, ⟨⟨hbpos, hb⟩, he.symm⟩, ?_⟩
  intro y hy
  have hmod : L*y ≡ L*b [MOD d] := hy.2.symm.trans he.symm
  have hcancel : y ≡ b [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime hL.symm.gcd_eq_one hmod
  change y % d = b % d at hcancel
  simpa only [Nat.mod_eq_of_lt hy.1.2, Nat.mod_eq_of_lt hb] using hcancel

/-- The literal least-common-multiple condition on the three reduced
denominators appearing in the manuscript's GPRV (Irr) check. -/
def EulerIrr (N m : ℕ) : Prop :=
  Nat.lcm (1 - (1 - upperParameter N m)).den
    (Nat.lcm ((1 - upperParameter N m) - 1).den
      (upperParameter N m - 1).den) = N

theorem eulerIrr_of_exactDenominators (N m : ℕ)
    (h : EulerExactDenominators N m) : EulerIrr N m := by
  rcases h with ⟨h1,h2,h3⟩
  unfold EulerIrr
  rw [h1,h2,h3]
  simp

/-- Manuscript-level path statement including the explicit GPRV
least-common-multiple condition. The path is prescribed in the manuscript
before the lemma, with the zero-based edge j corresponding to j+1 there.
We retain the complete-block restrictions in this interface. -/
theorem generalblock_complete_path (s : ℕ) (N m p a : ℕ → ℕ)
    (hprim : (m 0).Coprime (N 0))
    (hrange : ∀ j ≤ s, 0 < m j ∧ m j < N j)
    (hodd : ∀ j ≤ s, Odd (N j))
    (hprime : ∀ j < s, (p j).Prime)
    (hexp : ∀ j < s, 0 < a j)
    (hcop : ∀ j < s, (p j ^ a j).Coprime (N (j+1)))
    (hblock : ∀ j < s, N j = p j ^ a j * N (j+1))
    (htransport : ∀ j < s, m j % N (j+1) =
      (p j ^ a j * m (j+1)) % N (j+1)) :
    (∀ j < s, BlockEquivalent (p j) (N j) (m j) (N (j+1)) (m (j+1))) ∧
    (∀ j ≤ s, (m j).Coprime (N j) ∧ SymmetricGeneric (N j) (m j) ∧
      EulerExactDenominators (N j) (m j) ∧ EulerIrr (N j) (m j)) ∧
    (∀ j < s, ∃! b : ℕ, (0 < b ∧ b < N (j+1)) ∧
      m j % N (j+1) = (p j ^ a j * b) % N (j+1)) := by
  obtain ⟨he, hv⟩ := generalblock_path s N m p a hprim hrange hprime hblock htransport
  refine ⟨he, ?_, ?_⟩
  · intro j hj
    obtain ⟨hc,hg,hd⟩ := hv j hj
    exact ⟨hc,hg,hd,eulerIrr_of_exactDenominators _ _ hd⟩
  · intro j hj
    have h := (hv j (by omega)).1
    rw [hblock j hj] at h
    have hr := hrange (j+1) (by omega)
    exact existsUnique_transported_numerator (p j ^ a j) (N (j+1)) (m j)
      (by omega) (hcop j hj) h

end PaperIII
