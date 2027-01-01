import PaperIII.DenseEulerResidualComparison
import PaperIII.ActualEdgeFieldEquality
import PaperIII.ActualCyclotomicKernel
import PaperIII.EdgeDescentAssembly

/-! Lemma 37 for specified effective residual representations. The
source irreducibility is over the actual field of Definition 29.
The two possible twists are retained; their Hecke interpretation and
the motivic trace comparisons are separate. -/
namespace PaperIII.CyclotomicEulerEdge
open NumberField ManuscriptFields ActualQuadraticRestriction ActualCyclotomicKernel
open Manuscript29EdgeCertificate
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (N ell : ℕ) [NeZero N] [NeZero ell]
  {E : Type*} [Field E] [NumberField E] (P : Ideal (𝓞 E)) [P.IsMaximal]

theorem edge_source_irreducible (hd : ell ∣ N) (hodd : 2 < ell)
    (r : SpecializedResidualRep N P) (h : EdgewiseIrreducible N ell P r) :
    Representation.IsIrreducible
      (show Representation (ResidueClosure P) (quadraticQuotient N).ker
        (Fin 2 → ResidueClosure P) from
        (FinalOddness.matrixRep r).comp (quadraticQuotient N).ker.subtype) := by
  unfold EdgewiseIrreducible at h
  rw [ActualEdgeFieldEquality.edge_subgroup_is_quadratic_kernel N ell hd hodd] at h
  exact h

theorem common_prime_twist
    [TopologicalSpace (ResidueClosure P)] [T2Space (ResidueClosure P)]
    [ContinuousAdd (ResidueClosure P)]
    (hd : ell ∣ N) (hodd : 2 < ell) (hN : 2 < N)
    (r s : SpecializedResidualRep N P) (hirr : EdgewiseIrreducible N ell P r)
    [Representation.IsSemisimpleRepresentation
      (show Representation (ResidueClosure P) (quadraticQuotient N).ker
        (Fin 2 → ResidueClosure P) from
        (FinalOddness.matrixRep s).comp (quadraticQuotient N).ker.subtype)]
    (S : Set (quadraticQuotient N).ker) (hS : Dense (DenseFrobeniusPromotion.conjugates S))
    (hrt : Continuous (r.comp (quadraticQuotient N).ker.subtype))
    (hst : Continuous (s.comp (quadraticQuotient N).ker.subtype))
    (a d m b : ℕ) (hblock : N = ell^a*d)
    (hell : ell.Prime) (hP : (ell : 𝓞 E) ∈ P) (hm : m % d = (ell^a*b) % d)
    {F : (quadraticQuotient N).ker → Type*} [∀ g, Field (F g)] [∀ g, Fintype (F g)]
    (chi : ∀ g, MulChar (F g) (𝓞 E)) (t : ∀ g, F g)
    (hc : ∀ g ∈ S, chi g ^ N = 1)
    (hr : ∀ g ∈ S, (r g.val).trace =
      algebraMap ((𝓞 E) ⧸ P) (ResidueClosure P)
        (Ideal.Quotient.mk P (actualEulerT (chi g ^ m) (t g))))
    (hs : ∀ g ∈ S, (s g.val).trace =
      algebraMap ((𝓞 E) ⧸ P) (ResidueClosure P)
        (Ideal.Quotient.mk P (actualEulerT ((chi g ^ (ell^a))^b) (t g))))
    (h2 : (2 : ResidueClosure P) ≠ 0) :
    ∃ (η : (Qbar ≃ₐ[real N] Qbar) →* ℤˣ)
      (e : (Fin 2 → ResidueClosure P) ≃ₗ[ResidueClosure P] (Fin 2 → ResidueClosure P)),
      (η = 1 ∨ η = quadraticIntegralCharacter N hN) ∧
      (∀ g, η g * η g = 1) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        ((Units.map (Int.castRingHom (ResidueClosure P)) (η g) : (ResidueClosure P)ˣ).val) •
          e (FinalOddness.matrixRep s g v) := by
  let q := quadraticQuotient N
  letI := edge_source_irreducible N ell P hd hodd r hirr
  have ht := EulerEdgeTraceIntegration.common_prime_euler_trace
    (r.comp q.ker.subtype) (s.comp q.ker.subtype) S P
    (algebraMap ((𝓞 E) ⧸ P) (ResidueClosure P)) ell a d m b hell hP hm
    chi t (fun g hg => by rw [← hblock]; exact hc g hg) hr hs
  have hp := DenseEulerResidualComparison.dense_residual_coefficients
    (r.comp q.ker.subtype) (s.comp q.ker.subtype) S hS h2 hrt hst ht
  have hc' : ∀ g : q.ker, (FinalOddness.matrixRep r).character g.val =
      (FinalOddness.matrixRep s).character g.val := by
    intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    have hh : (r g.val).charpoly = (s g.val).charpoly := hp g
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,hh]
  have hdet : ∀ g : q.ker, (FinalOddness.matrixRep r g.val).det =
      (FinalOddness.matrixRep s g.val).det := by
    intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have hh : (r g.val).charpoly = (s g.val).charpoly := hp g
    simpa [Matrix.charpoly_fin_two] using
      congrArg (fun p : Polynomial (ResidueClosure P) => p.coeff 0) hh
  obtain ⟨δ,e,hδ,he⟩ := EdgeDescentAssembly.edge_from_restriction_coefficients
    (quadraticQuotient N) (quadraticQuotient_surjective N) (quadraticQuotient_card N hN)
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) (by simp) hc' hdet
  rcases hδ with rfl | rfl
  · refine ⟨1,e,Or.inl rfl,by simp,?_⟩
    intro g v
    simpa using he g v
  · refine ⟨quadraticIntegralCharacter N hN,e,Or.inr rfl,
      quadraticIntegralCharacter_sq N hN,?_⟩
    intro g v
    rw [quadraticIntegralCharacter_reduction]
    exact he g v

end
end PaperIII.CyclotomicEulerEdge
