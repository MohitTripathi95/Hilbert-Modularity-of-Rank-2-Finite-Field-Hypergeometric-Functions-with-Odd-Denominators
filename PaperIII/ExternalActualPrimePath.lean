import PaperIII.ExternalPrimeTracePromotion
import PaperIII.PointwisePlacePropagation

/-! Backward propagation along the actual odd-denominator block path.
At each vertex the compatible traces are indexed by arithmetic
prime ideals, and density is supplied by the verified Chebotarev
port. The terminal system and the one-place automorphic edge lift
are explicit hypotheses, as required by the manuscript criterion. -/
namespace PaperIII.ExternalActualPrimePath
open NumberField ManuscriptFields Manuscript29EdgeCertificate
open AbsoluteGaloisQuotients ExternalChebotarevBridge AlgebraicTracePromotion
open ExternalPrimeTracePromotion
noncomputable section
attribute [local instance] Ideal.Quotient.field

-- The real cyclotomic subfield already has finite degree over Q.
-- Supply the NumberField structure locally rather than assume it on each vertex.
local instance realNumberField (N : ℕ) [NeZero N] : NumberField (real N) where
  to_charZero := inferInstance
  to_finiteDimensional := ManuscriptFields.real_finite N
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1000000
variable {E I : Type*} [Field E] [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

theorem all_vertices_actual_prime_places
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
    (η : ∀ j, AbsGal (real (N j)) →* Eˣ) (hη : ∀ j, Continuous (η j))
    (r s : ∀ j i, AbsGal (real (N j)) →* Matrix (Fin 2) (Fin 2) (C i))
    (bad : ∀ j, I → Set (Ideal (𝓞 (real (N j)))))
    (hbad : ∀ j i, (bad j i).Finite)
    (T A : ∀ j, Ideal (𝓞 (real (N j))) → E)
    (hr : ∀ j i q, q ∉ bad j i → q.IsPrime →
      (r j i (chosenArithmeticFrobenius q)).trace = ι i (T j q))
    (hs : ∀ j i q, q ∉ bad j i → q.IsPrime →
      (s j i (chosenArithmeticFrobenius q)).trace = ι i (A j q))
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
  exact promote_actual_prime_traces ι (η j) (hη j) (r j) (s j) (i₀ j)
    (bad j) (hbad j) (T j) (A j) (hr j) (hs j) (hrt j) (hst j)
    (onePlace j hj (hb j hj) hnext hres)

end
end PaperIII.ExternalActualPrimePath
