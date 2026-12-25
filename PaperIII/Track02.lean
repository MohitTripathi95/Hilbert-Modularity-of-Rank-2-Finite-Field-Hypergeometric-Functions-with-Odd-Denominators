import PaperIII.LatticeConclusion
import PaperIII.LatticeMatching
import PaperIII.RevisedProof62
import PaperIII.RevisedStableLatticeBases

-- Lattices and specialization | 6.2, 6.1, 6.3, 6.4, 6.6, 6.7, 6.8
-- Compare adjacent stable lattices by exact sequences and cancel their common composition factors. Check scalar extension to the common residue field. Build the finite cover argument independently.

-- Replay actual factor multiplicities after explicit inverse-index transport.

-- Replay actual interval additivity via concatenation of composition series.

-- Recheck quotient weights after simultaneous transport of the two endpoints.


namespace PaperIII.Revised62
open AdjacentLatticeQuotients
section
variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

-- Iterate the actual factor-product comparison along a finite stable
-- lattice chain. Existence of these series in the arithmetic application
-- is a separate obligation, not a premise of a manuscript certificate.
theorem lattice_chain_graded_equiv
    (f : M →ₗ[S] M) (hf : Function.Injective f)
    (C : ℕ → Submodule S M)
    (s gap : ℕ → CompositionSeries (Submodule S M))
    (hshead : ∀ i, (s i).head = (C i).map f)
    (hslast : ∀ i, (s i).last = C i)
    (hghead : ∀ i, (gap i).head = C (i+1))
    (hglast : ∀ i, (gap i).last = C i)
    (n : ℕ) :
    Nonempty ((∀ i : Fin (s 0).length, compositionFactor (s 0) i) ≃ₗ[S]
      (∀ i : Fin (s n).length, compositionFactor (s n) i)) := by
  induction n with
  | zero => exact ⟨LinearEquiv.refl S _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨d⟩ := lattice_graded_equiv f hf (s (n+1)) (s n) (gap n)
      (by rw [hshead, hghead]) (by rw [hslast, hghead])
      (by rw [hshead, hglast]) (by rw [hslast, hglast])
    exact ⟨e.trans d.symm⟩

end
end PaperIII.Revised62
