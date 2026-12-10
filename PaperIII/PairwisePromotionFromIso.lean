import PaperIII.ArithmeticContinuityAndTwists
import PaperIII.StableLatticeAssembly

/-! Pairwise compatibility at the reference place and each target
place, with the actual initial representation equivalence. The dense
sets may vary with the places. The external arithmetic bridge supplies
density; no automorphic Galois system is constructed here. -/
namespace PaperIII.PairwisePromotionFromIso
noncomputable section
variable {G E I : Type*} [Group G] [TopologicalSpace G] [Field E]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]

theorem promote_from_one_iso
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (C i))
    (chi : ∀ i, G →* (C i)ˣ) (i₀ : I)
    (S : I → Set G) (hS : ∀ i, Dense (DenseFrobeniusPromotion.conjugates (S i)))
    (P Q : G → Polynomial E)
    (hr : ∀ i g, g ∈ S i → (r i g).charpoly = (P g).map (iota i) ∧
      (r i₀ g).charpoly = (P g).map (iota i₀))
    (hs : ∀ i g, g ∈ S i → (TrackCTwists.twist (chi i) (s i) g).charpoly = (Q g).map (iota i) ∧
      (TrackCTwists.twist (chi i₀) (s i₀) g).charpoly = (Q g).map (iota i₀))
    (h₀ : Representation.Equiv (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i₀) (s i₀))))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    (hc : ∀ i, Continuous (fun g => (chi i g : C i)))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i)))) := by
  intro i
  letI := ArithmeticContinuityAndTwists.twist_semisimple (s i) (chi i)
  apply ArithmeticContinuityAndTwists.dense_frobenius_comparison
    (r i) (TrackCTwists.twist (chi i) (s i)) (S i) (hS i)
    (by norm_num) (hrt i)
    (ArithmeticContinuityAndTwists.continuous_twist (s i) (chi i) (hst i) (hc i))
  intro g hg
  have ht : (r i₀ g).trace = (TrackCTwists.twist (chi i₀) (s i₀) g).trace := by
    rw [← ComparisonIntegration.matrix_character,← ComparisonIntegration.matrix_character]
    exact congrFun (Representation.char_iso h₀) g
  have hd : (r i₀ g).det = (TrackCTwists.twist (chi i₀) (s i₀) g).det := by
    rw [← FinalOddness.matrixRep_det,← FinalOddness.matrixRep_det]
    exact RankTwoSemisimplification.intertwines_det _ _ h₀.toLinearEquiv
      (fun h v => Representation.IntertwiningMap.isIntertwining _ _ h₀.toIntertwiningMap h v) g
  have hp : (r i₀ g).charpoly = (TrackCTwists.twist (chi i₀) (s i₀) g).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]
  rw [(hr i g hg).2,(hs i g hg).2] at hp
  have hPQ := CompatiblePromotion.polynomial_embedding_injective (iota i₀) hp
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,
    (hr i g hg).1,(hs i g hg).1,hPQ]

end
end PaperIII.PairwisePromotionFromIso
