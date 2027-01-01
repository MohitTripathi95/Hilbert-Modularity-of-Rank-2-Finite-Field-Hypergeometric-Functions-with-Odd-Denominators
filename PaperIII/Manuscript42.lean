import PaperIII.NearTermBCM

/-! Manuscript lemma 42, lines 2223–2262. The two published rank-two
formulas are represented separately, by a product over Fin 2 and by
the explicit product of its two factors. We use the actual Gauss sum
and the actual generator order q-1. -/
namespace PaperIII.Manuscript42
open LemmaParameters NearTermBCM
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]

def gprvTerm (omega : MulChar F K) (psi : AddChar F K)
    (a b c d j : ℤ) (t : F) : K :=
  (∏ i : Fin 2,
    (indexedGauss omega psi (j+(![a,b] : Fin 2 → ℤ) i) *
      indexedGauss omega psi (-j-(![c,d] : Fin 2 → ℤ) i)) /
    (indexedGauss omega psi ((![a,b] : Fin 2 → ℤ) i) *
      indexedGauss omega psi (-(![c,d] : Fin 2 → ℤ) i))) *
  (omega^j) (((-1:F)^2)*t)

def bcmTerm (omega : MulChar F K) (psi : AddChar F K)
    (a b c d j : ℤ) (t : F) : K :=
  publishedRankTwoTerm omega psi a b c d j t

theorem gauss_zero_extended [DecidableEq F] (omega : MulChar F K) (psi : AddChar F K) (j : ℤ) :
    indexedGauss omega psi j =
      ∑ x ∈ Finset.univ.filter (fun x : F => x ≠ 0), (omega^j) x * psi x := by
  classical
  unfold indexedGauss gaussSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · subst x
    simp [MulChar.map_zero]
  · simp [hx]

theorem bcm_gprv_normalization
    (omega : MulChar F K) (psi : AddChar F K)
    (hw : orderOf omega = Fintype.card F - 1)
    (t : F) :
    let n := Fintype.card F - 1
    let h : ℤ := (n : ℤ) / 3
    (∀ j : ℤ,
      gprvTerm omega psi h (2*h) n n j t =
        levelThreeDisplayedTerm omega psi h j t ∧
      bcmTerm omega psi h (2*h) n n j t =
        levelThreeDisplayedTerm omega psi h j t) ∧
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n, gprvTerm omega psi h (2*h) n n j t) =
      (1 / (1-(Fintype.card F:K))) *
        (∑ j ∈ Finset.range n, levelThreeDisplayedTerm omega psi h j t) ∧
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n, bcmTerm omega psi h (2*h) n n j t) =
      (1 / (1-(Fintype.card F:K))) *
        (∑ j ∈ Finset.range n, levelThreeDisplayedTerm omega psi h j t) := by
  dsimp
  have hp : omega^(Fintype.card F-1) = 1 := by
    rw [← hw]
    exact pow_orderOf_eq_one omega
  have ht (j : ℤ) :
      gprvTerm omega psi ((↑(Fintype.card F-1):ℤ)/3) (2*((↑(Fintype.card F-1):ℤ)/3))
        (↑(Fintype.card F-1):ℤ) (↑(Fintype.card F-1):ℤ) j t =
      levelThreeDisplayedTerm omega psi ((↑(Fintype.card F-1):ℤ)/3) j t := by
    simpa [gprvTerm,Fin.prod_univ_two,publishedRankTwoTerm,div_mul_div_comm] using
      level_three_term_equality omega psi (Fintype.card F-1) hp
        ((↑(Fintype.card F-1):ℤ)/3) j t
  refine ⟨fun j => ⟨ht j,level_three_term_equality omega psi _ hp _ j t⟩,?_,?_⟩
  · congr 1
    exact Finset.sum_congr rfl (fun j _ => ht j)
  · exact level_three_sum_equality omega psi _ hp t

end
end PaperIII.Manuscript42
