import PaperIII.AlgebraicTracePromotion
import PaperIII.ParallelInduction
import PaperIII.Manuscript29EdgeCertificate
import PaperIII.ActualCyclotomicKernel

/-! Theorem 40 in its manuscript pointwise form. An edge provides
one place. Pairwise compatible traces and backward induction give all
places along the specified path. The actual one-place automorphy
step is still an input. -/
namespace PaperIII.PointwisePlacePropagation
open NumberField ManuscriptFields Manuscript29EdgeCertificate AlgebraicTracePromotion
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 900000
variable {E I : Type*} [Field E] [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

theorem all_vertices_all_places
    (n : ℕ) (N m p a : ℕ → ℕ) [∀ j, NeZero (N j)] [∀ j, NeZero (p j)]
    (hprim : (m 0).Coprime (N 0))
    (hrange : ∀ j ≤ n, 0 < m j ∧ m j < N j)
    (hprime : ∀ j < n, (p j).Prime)
    (hblock : ∀ j < n, N j = p j ^ a j * N (j+1))
    (htransport : ∀ j < n, m j % N (j+1) = (p j ^ a j * m (j+1)) % N (j+1))
    {D : ℕ → Type*} [∀ j, Field (D j)] [∀ j, NumberField (D j)]
    (P : ∀ j, Ideal (𝓞 (D j))) [∀ j, (P j).IsMaximal]
    (u : ∀ j, SpecializedResidualRep (N j) (P j))
    (ι : ∀ i, E →+* C i) (i₀ : ℕ → I)
    (η : ∀ j, (Qbar ≃ₐ[real (N j)] Qbar) →* Eˣ) (hη : ∀ j, Continuous (η j))
    (r s : ∀ j i, (Qbar ≃ₐ[real (N j)] Qbar) →* Matrix (Fin 2) (Fin 2) (C i))
    (S : ∀ j, I → Set (Qbar ≃ₐ[real (N j)] Qbar))
    (hS : ∀ j i, Dense (DenseFrobeniusPromotion.conjugates (S j i)))
    (T U : ∀ j, (Qbar ≃ₐ[real (N j)] Qbar) → E)
    (hr : ∀ j i g, g ∈ S j i →
      (r j i g).trace = ι i (T j g) ∧ (r j (i₀ j) g).trace = ι (i₀ j) (T j g))
    (hs : ∀ j i g, g ∈ S j i →
      (s j i g).trace = ι i (U j g) ∧ (s j (i₀ j) g).trace = ι (i₀ j) (U j g))
    (hrt : ∀ j i, Continuous (r j i)) (hst : ∀ j i, Continuous (s j i))
    [∀ j i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r j i))]
    [∀ j i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s j i))]
    (terminal : ∀ i, MatchesAt ι (η n) (r n) (s n) i)
    (edges : ∀ j < n, EdgewiseIrreducible (N j) (p j) (P j) (u j))
    (onePlace : ∀ j < n,
      PaperIII.BlockEquivalent (p j) (N j) (m j) (N (j+1)) (m (j+1)) →
      (∀ i, MatchesAt ι (η (j+1)) (r (j+1)) (s (j+1)) i) →
      EdgewiseIrreducible (N j) (p j) (P j) (u j) →
      MatchesAt ι (η j) (r j) (s j) (i₀ j)) :
    ∀ j ≤ n, ∀ i, MatchesAt ι (η j) (r j) (s j) i := by
  have hb := (PaperIII.generalblock_path n N m p a hprim hrange hprime hblock htransport).1
  refine ParallelInduction.backward_induction n
    (fun j => ∀ i, MatchesAt ι (η j) (r j) (s j) i)
    (fun j => EdgewiseIrreducible (N j) (p j) (P j) (u j)) terminal edges ?_
  intro j hj hnext hres
  exact promote_traces ι (η j) (r j) (s j) (hη j) (i₀ j) (S j) (hS j)
    (T j) (U j) (hr j) (hs j) (hrt j) (hst j) (onePlace j hj (hb j hj) hnext hres)

end
end PaperIII.PointwisePlacePropagation
