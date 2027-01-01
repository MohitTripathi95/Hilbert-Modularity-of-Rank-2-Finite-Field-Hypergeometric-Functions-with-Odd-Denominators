import PaperIII.LemmaParameters
import PaperIII.UniformGPRV
/-! Lemma 42: compare the published rank-two summands before multiplying
by the common factor 1/(1-q). The definitions use the same additive
and multiplicative character and no change of parameter. -/
namespace PaperIII.NearTermBCM
open LemmaParameters
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]
def publishedRankTwoTerm (omega : MulChar F K) (psi : AddChar F K)
    (a b c d j : ℤ) (t : F) : K :=
  (indexedGauss omega psi (j+a) * indexedGauss omega psi (-j-c) /
    (indexedGauss omega psi a * indexedGauss omega psi (-c))) *
  (indexedGauss omega psi (j+b) * indexedGauss omega psi (-j-d) /
    (indexedGauss omega psi b * indexedGauss omega psi (-d))) *
  (omega^j) (((-1:F)^2)*t)

def levelThreeDisplayedTerm (omega : MulChar F K) (psi : AddChar F K)
    (h j : ℤ) (t : F) : K :=
  (indexedGauss omega psi (j+h) * indexedGauss omega psi (j+2*h) *
    indexedGauss omega psi (-j)^2 /
    (indexedGauss omega psi h * indexedGauss omega psi (2*h) *
      indexedGauss omega psi 0^2)) * (omega^j) t

theorem level_three_term_equality (omega : MulChar F K) (psi : AddChar F K)
    (n : ℕ) (hw : omega^n = 1) (h j : ℤ) (t : F) :
    publishedRankTwoTerm omega psi h (2*h) n n j t =
      levelThreeDisplayedTerm omega psi h j t := by
  have h0 : indexedGauss omega psi (-(n:ℤ)) = indexedGauss omega psi 0 := by
    simpa only [zero_sub] using indexedGauss_period omega psi n hw 0
  unfold publishedRankTwoTerm levelThreeDisplayedTerm
  rw [indexedGauss_period omega psi n hw (-j),h0,neg_one_sq,one_mul]
  simp only [div_mul_div_comm]
  congr 1
  congr 1 <;> ring

theorem level_three_sum_equality (omega : MulChar F K) (psi : AddChar F K)
    (n : ℕ) (hw : omega^n = 1) (t : F) :
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n,
        publishedRankTwoTerm omega psi (n/3:ℤ) (2*(n/3:ℤ)) n n j t) =
    (1 / (1-(Fintype.card F:K))) *
      (∑ j ∈ Finset.range n, levelThreeDisplayedTerm omega psi (n/3:ℤ) j t) := by
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact level_three_term_equality omega psi n hw _ _ t
end
end PaperIII.NearTermBCM
