import PaperIII.GeneralBlock
import PaperIII.EdgeBookkeeping

/-! Track G. Relative proof of the induction in theorem 40.
The automorphic propagation theorem (proposition 39) is an explicit
input, not an axiom or a proved automorphy result. -/
namespace PaperIII.ParallelInduction

theorem backward_induction (n : ℕ) (I R : ℕ → Prop)
    (terminal : I n) (edges : ∀ j < n, R j)
    (step : ∀ j < n, I (j+1) → R j → I j) :
    ∀ j ≤ n, I j := by
  intro j hj
  have aux : ∀ d : ℕ, d ≤ n → I (n-d) := by
    intro d
    induction d with
    | zero => simpa using terminal
    | succ d ih =>
      intro hd
      have he : n-(d+1) < n := by omega
      apply step _ he
      · have h := ih (by omega)
        have hidx : n-(d+1)+1 = n-d := by omega
        rwa [hidx]
      · exact edges _ he
  have h := aux (n-j) (by omega)
  have he : n-(n-j)=j := by omega
  rwa [he] at h

/-- Theorem 40's backward induction on the exact block-removal path.
The compatible-system automorphy predicates and the residual edge
conditions must be instantiated by the actual geometric and
automorphic constructions. -/
theorem pointwise_block_lowering_relative (n : ℕ)
    (N m p a : ℕ → ℕ) (I R : ℕ → Prop)
    (hprim : (m 0).Coprime (N 0))
    (hrange : ∀ j ≤ n, 0 < m j ∧ m j < N j)
    (hprime : ∀ j < n, (p j).Prime)
    (hblock : ∀ j < n, N j = p j ^ a j * N (j+1))
    (htransport : ∀ j < n, m j % N (j+1) =
      (p j ^ a j * m (j+1)) % N (j+1))
    (terminal : I n) (edges : ∀ j < n, R j)
    (prop39 : ∀ j < n, PaperIII.BlockEquivalent (p j) (N j) (m j) (N (j+1)) (m (j+1)) →
      I (j+1) → R j → I j) : I 0 := by
  have hb := (PaperIII.generalblock_path n N m p a hprim hrange hprime hblock htransport).1
  exact backward_induction n I R terminal edges
    (fun j hj => prop39 j hj (hb j hj)) 0 (Nat.zero_le n)

end PaperIII.ParallelInduction
