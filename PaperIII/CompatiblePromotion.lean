import PaperIII.FrobeniusComparison
import Mathlib
/-! Lemma 32: actual common algebraic Frobenius polynomials,
with different coefficient fields at each place and injective
coefficient embeddings. No comparison of characteristic-zero
coefficient fields by a reduction map. -/
namespace PaperIII.CompatiblePromotion
open Matrix
noncomputable section
variable {E I G : Type*} [Field E] [Group G]
variable {K : I → Type*} [∀ i, Field (K i)]

def CompatiblePolynomials {n : ℕ}
    (iota : ∀ i, E →+* K i) (r : ∀ i, G →* Matrix (Fin n) (Fin n) (K i))
    (S : Set G) (P : G → Polynomial E) : Prop :=
  ∀ i g, g ∈ S → (r i g).charpoly = (P g).map (iota i)

theorem polynomial_embedding_injective {L : Type*} [Field L] (i : E →+* L) :
    Function.Injective (Polynomial.map i) := by
  intro P Q h
  ext j
  apply i.injective
  simpa only [Polynomial.coeff_map] using congrArg (fun f : Polynomial L => f.coeff j) h

theorem promote_frobenius_polynomials {n : ℕ}
    (iota : ∀ i, E →+* K i)
    (r s : ∀ i, G →* Matrix (Fin n) (Fin n) (K i))
    (S : Set G) (P Q : G → Polynomial E) (i₀ : I)
    (hr : CompatiblePolynomials iota r S P)
    (hs : CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly) :
    ∀ i g, g ∈ S → (r i g).charpoly = (s i g).charpoly := by
  intro i g hg
  have h := h₀ g hg
  rw [hr i₀ g hg,hs i₀ g hg] at h
  have hPQ := polynomial_embedding_injective (iota i₀) h
  rw [hr i g hg,hs i g hg,hPQ]

theorem promote_frobenius_traces {n : ℕ}
    (iota : ∀ i, E →+* K i)
    (r s : ∀ i, G →* Matrix (Fin n) (Fin n) (K i))
    (S : Set G) (P Q : G → Polynomial E) (i₀ : I)
    (hr : CompatiblePolynomials iota r S P)
    (hs : CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly) :
    ∀ i g, g ∈ S → (r i g).trace = (s i g).trace := by
  intro i g hg
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,
    promote_frobenius_polynomials iota r s S P Q i₀ hr hs h₀ i g hg]

end
end PaperIII.CompatiblePromotion
