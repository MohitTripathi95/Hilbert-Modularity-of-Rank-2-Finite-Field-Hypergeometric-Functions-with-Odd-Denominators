import PaperIII.BlockParameters

/-! Exact parameter conditions for the complete-block lemma.
The additive-circle approach is informed by AxiomProver's
Hypergeometric/Parameters.lean in the author's supplied archive.
We use Mathlib's exact additive order formula to recover rational denominators. -/

namespace PaperIII
set_option autoImplicit false

/-- Ordered representatives of the symmetric datum; multiplicities retained. -/
def upperParameter (N m : ℕ) : ℚ := (m : ℚ) / N

/-- Both upper parameters are nonzero modulo the integers, whereas
both lower parameters are the class of 1, namely zero. -/
def SymmetricGeneric (N m : ℕ) : Prop :=
  ((upperParameter N m : ℚ) : AddCircle (1 : ℚ)) ≠ 0 ∧
  ((1 - upperParameter N m : ℚ) : AddCircle (1 : ℚ)) ≠ 0

/-- Exact reduced denominators of the three GPRV differences d-b, b-c, a-d. -/
def EulerExactDenominators (N m : ℕ) : Prop :=
  (1 - (1 - upperParameter N m)).den = N ∧
  ((1 - upperParameter N m) - 1).den = N ∧
  (upperParameter N m - 1).den = N

/-- Componentwise prime equivalence with ordered representatives. -/
def BlockEquivalent (p Ns ms Nt mt : ℕ) : Prop :=
  ∃ a : ℕ, ∃ c : ℤ,
    upperParameter Ns ms - upperParameter Nt mt = (c : ℚ) / (p : ℚ)^a ∧
    (1 - upperParameter Ns ms) - (1 - upperParameter Nt mt) =
      -(c : ℚ) / (p : ℚ)^a

theorem openUnit_mod_one_ne_zero {q : ℚ} (h₀ : 0 < q) (h₁ : q < 1) :
    (q : AddCircle (1 : ℚ)) ≠ 0 := by
  rw [ne_eq, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have hn₀ : (0 : ℤ) < n := by exact_mod_cast (hn ▸ h₀)
  have hn₁ : n < (1 : ℤ) := by exact_mod_cast (hn ▸ h₁)
  omega

theorem symmetricGeneric_of_range (N m : ℕ) (hm : 0 < m) (hmN : m < N) :
    SymmetricGeneric N m := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := primitive_parameters_interval N m hm hmN
  exact ⟨openUnit_mod_one_ne_zero h₀ h₁, openUnit_mod_one_ne_zero h₂ h₃⟩

theorem upperParameter_den (N m : ℕ) (hN : 0 < N) (hm : m.Coprime N) :
    (upperParameter N m).den = N := by
  have horder : addOrderOf ((upperParameter N m : ℚ) : AddCircle (1 : ℚ)) = N := by
    simpa only [upperParameter, mul_one] using
      (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ)) hN hm.gcd_eq_one)
  have hden : addOrderOf ((upperParameter N m : ℚ) : AddCircle (1 : ℚ)) =
      (upperParameter N m).den := by
    simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ))
      (q := upperParameter N m))
  exact hden.symm.trans horder

theorem eulerExactDenominators_of_coprime (N m : ℕ) (hN : 0 < N)
    (hm : m.Coprime N) : EulerExactDenominators N m := by
  have hden := upperParameter_den N m hN hm
  let q := upperParameter N m
  change (1 - (1 - q)).den = N ∧ ((1 - q) - 1).den = N ∧ (q - 1).den = N
  have h₁ : 1 - (1 - q) = q := by ring
  have h₂ : (1 - q) - 1 = -q := by ring
  have h₃ : ((q - 1 : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have h₄ : (q - 1).den = q.den := by
    have ha : addOrderOf ((q - 1 : ℚ) : AddCircle (1 : ℚ)) = (q - 1).den := by
      simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q - 1))
    have hb : addOrderOf ((q : ℚ) : AddCircle (1 : ℚ)) = q.den := by
      simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q))
    rw [h₃] at ha
    exact ha.symm.trans hb
  rw [h₁, h₂, Rat.den_neg_eq_den, h₄]
  exact ⟨hden, hden, hden⟩

theorem blockEquivalent_of_transport (p a d m b : ℕ) (hp : p.Prime)
    (hd : 0 < d) (hm : m % d = (p^a*b) % d) :
    BlockEquivalent p (p^a*d) m d b := by
  obtain ⟨c, hc⟩ := edge_parameter_transport (p^a) d m b
    (pow_ne_zero _ hp.ne_zero) hd.ne' hm
  have h : upperParameter (p^a*d) m - upperParameter d b =
      (c : ℚ) / (p : ℚ)^a := by
    simpa only [upperParameter, Nat.cast_mul, Nat.cast_pow] using hc
  refine ⟨a, c, h, ?_⟩
  rw [neg_div]
  linarith

/-- Path formulation of lem:generalblock for a prescribed sequence of
complete blocks and reduced numerator representatives. Indices are zero-based. -/
theorem generalblock_path (s : ℕ) (N m p a : ℕ → ℕ)
    (hprim : (m 0).Coprime (N 0))
    (hrange : ∀ j ≤ s, 0 < m j ∧ m j < N j)
    (hprime : ∀ j < s, (p j).Prime)
    (hblock : ∀ j < s, N j = p j ^ a j * N (j+1))
    (htransport : ∀ j < s, m j % N (j+1) =
      (p j ^ a j * m (j+1)) % N (j+1)) :
    (∀ j < s, BlockEquivalent (p j) (N j) (m j) (N (j+1)) (m (j+1))) ∧
    (∀ j ≤ s, (m j).Coprime (N j) ∧ SymmetricGeneric (N j) (m j) ∧
      EulerExactDenominators (N j) (m j)) := by
  have hc : ∀ j ≤ s, (m j).Coprime (N j) := by
    intro j
    induction j with
    | zero => exact fun _ => hprim
    | succ j ih =>
      intro hj
      have hj' : j < s := by omega
      have h := ih (by omega)
      rw [hblock j hj'] at h
      exact edge_coprime (p j ^ a j) (N (j+1)) (m j) (m (j+1)) h
        (htransport j hj')
  constructor
  · intro j hj
    rw [hblock j hj]
    exact blockEquivalent_of_transport (p j) (a j) (N (j+1)) (m j) (m (j+1))
      (hprime j hj) (lt_trans (hrange (j+1) (by omega)).1 (hrange (j+1) (by omega)).2)
      (htransport j hj)
  · intro j hj
    obtain ⟨hm, hmN⟩ := hrange j hj
    exact ⟨hc j hj, symmetricGeneric_of_range (N j) (m j) hm hmN,
      eulerExactDenominators_of_coprime (N j) (m j) (lt_trans hm hmN) (hc j hj)⟩

end PaperIII
