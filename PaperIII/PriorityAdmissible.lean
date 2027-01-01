import PaperIII.LemmaMonodromy
import PaperIII.CyclotomicCharacters

/-! Source lemma 15, lem:admissibletriple, lines 505–520.
Exact-order and eigenbasis proof adapted from the supplied AxiomProver
Monodromy/Matrices.lean. We retain the actual three matrix formulas.
The comparison with GPRV Proposition 3.12 and actual labelled real
cyclotomic embeddings is not asserted as proved by these lemmas. -/
namespace PaperIII.PriorityAdmissible
open Matrix Polynomial
open LemmaMonodromy
noncomputable section
variable {K : Type*} [Field K]

theorem tau_ne_two {N : ℕ} (hN : 3 ≤ N) {z : K} (hz : IsPrimitiveRoot z N)
    {m : ℕ} (hm : m.Coprime N) : z ^ m + z⁻¹ ^ m ≠ 2 := by
  have hp := hz.pow_of_coprime m hm
  have hn : z ^ m ≠ 0 := hp.ne_zero (by omega)
  intro h
  rw [inv_pow] at h
  have h1 : z ^ m = 1 := by
    have : (z ^ m - 1) ^ 2 = 0 := by
      field_simp at h
      linear_combination h
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
  have hh := hp.eq_orderOf
  rw [h1, orderOf_one] at hh
  omega

theorem diagonalize_infinity {N : ℕ} (hN : 3 ≤ N) {z : K}
    (hz : IsPrimitiveRoot z N) {m : ℕ} (hm : m.Coprime N) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P.det ∧
      Uinf (z ^ m + z⁻¹ ^ m) * P = P * diagonal ![z ^ m, z⁻¹ ^ m] := by
  set l := z ^ m with hl
  have hp : IsPrimitiveRoot l N := hz.pow_of_coprime m hm
  have hl0 : l ≠ 0 := hp.ne_zero (by omega)
  have ht : z ^ m + z⁻¹ ^ m = l + l⁻¹ := by rw [inv_pow]
  have hll : l - l⁻¹ ≠ 0 := by
    intro h
    have h2 : l ^ 2 = 1 := by
      field_simp at h
      linear_combination h
    have := Nat.le_of_dvd two_pos (hp.dvd_of_pow_eq_one 2 h2)
    omega
  refine ⟨!![1,1;1-l,1-l⁻¹], ?_, ?_⟩
  · rw [det_fin_two_of]
    refine isUnit_iff_ne_zero.2 ?_
    intro h
    apply hll
    linear_combination h
  · rw [ht]
    simp only [inv_pow, ← hl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Uinf,mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem exact_infinity_order {N : ℕ} (hN : 3 ≤ N) {z : K}
    (hz : IsPrimitiveRoot z N) {m : ℕ} (hm : m.Coprime N) :
    orderOf (Uinf (z ^ m + z⁻¹ ^ m)) = N := by
  set l := z ^ m with hl
  have hp : IsPrimitiveRoot l N := hz.pow_of_coprime m hm
  have ht : z ^ m + z⁻¹ ^ m = l + l⁻¹ := by rw [inv_pow]
  obtain ⟨P,hP,hMP⟩ := diagonalize_infinity hN hz hm
  rw [ht] at hMP ⊢
  simp only [inv_pow, ← hl] at hMP
  set M := Uinf (l + l⁻¹)
  set D : Matrix (Fin 2) (Fin 2) K := diagonal ![l,l⁻¹] with hD
  have hpow : ∀ k : ℕ, M^k * P = P * D^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hMP, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  rw [hp.eq_orderOf]
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  have hDk : D^k = diagonal ![l^k,l⁻¹^k] := by
    rw [hD,diagonal_pow]
    congr 1
    ext i
    fin_cases i <;> simp
  constructor
  · intro h
    have h2 := hpow k
    rw [h,one_mul] at h2
    have h3 : D^k = 1 := by
      have hh := congrArg (P⁻¹ * ·) h2
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ hP, one_mul] at hh
      exact hh.symm
    have hh := congrFun (congrFun h3 0) 0
    rw [hDk] at hh
    simpa using hh
  · intro h
    have hD1 : D^k = 1 := by
      rw [hDk,inv_pow,h,inv_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h2 := hpow k
    rw [hD1,mul_one] at h2
    have hh := congrArg (· * P⁻¹) h2
    rwa [mul_assoc, Matrix.mul_nonsing_inv _ hP, mul_one] at hh

theorem cyclotomic_triple_core {N : ℕ} (hN : 3 ≤ N) {z : K}
    (hz : IsPrimitiveRoot z N) {m : ℕ} (hm : m.Coprime N) :
    let t := z^m + z⁻¹^m
    ((U0 : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
      (U1 t).det = 1 ∧ (Uinf t).det = 1) ∧
    U0 * U1 t * Uinf t = 1 ∧
    (U0 : Matrix (Fin 2) (Fin 2) K) ≠ 1 ∧
    (U0-1 : Matrix (Fin 2) (Fin 2) K)^2 = 0 ∧
    U1 t ≠ 1 ∧ (U1 t-1)^2 = 0 ∧
    orderOf (Uinf t) = N := by
  dsimp
  exact ⟨triple_det _,triple_product _,unipotent_U0.1,unipotent_U0.2,
    (unipotent_U1 _ (tau_ne_two hN hz hm)).1,
    (unipotent_U1 _ (tau_ne_two hN hz hm)).2,exact_infinity_order hN hz hm⟩

theorem labelled_triple_comparison {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (t' : S) (h : f t = t') :
    (U0 : Matrix (Fin 2) (Fin 2) R).map f = U0 ∧
    (U1 t).map f = U1 t' ∧ (Uinf t).map f = Uinf t' := by
  simpa only [h] using coefficient_map f t

end
end PaperIII.PriorityAdmissible
