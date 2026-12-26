import PaperIII.RevisedSemisimpleRestriction
import PaperIII.CyclotomicEulerEdge

-- Reduction paths | 1.2, 1.5, 7.1, 7.2, 7.3, 9.1
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Edge71
open CyclotomicEulerEdge
open NumberField ManuscriptFields ActualQuadraticRestriction ActualCyclotomicKernel
open Manuscript29EdgeCertificate
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (N ell : ℕ) [NeZero N] [NeZero ell]
  {E : Type*} [Field E] [NumberField E] (P : Ideal (𝓞 E)) [P.IsMaximal]


-- Semisimplicity is required only upstairs, where one takes the residual
-- semisimplification. Restriction to the cyclotomic kernel is derived.
theorem semisimple_edge_twist
    [TopologicalSpace (ResidueClosure P)] [T2Space (ResidueClosure P)]
    [ContinuousAdd (ResidueClosure P)]
    (hd : ell ∣ N) (hodd : 2 < ell) (hN : 2 < N)
    (r s : SpecializedResidualRep N P) (hirr : EdgewiseIrreducible N ell P r)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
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
  haveI : Representation.IsSemisimpleRepresentation
      (show Representation (ResidueClosure P) (quadraticQuotient N).ker
        (Fin 2 → ResidueClosure P) from
        (FinalOddness.matrixRep s).comp (quadraticQuotient N).ker.subtype) := by
    apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    letI := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (FinalOddness.matrixRep s)).mp inferInstance
    exact RevisedElementaryDescent.actual_normal_restriction_of_semisimple
      (quadraticQuotient N).ker (FinalOddness.matrixRep s)
  exact common_prime_twist N ell P hd hodd hN r s hirr S hS hrt hst a d m b
    hblock hell hP hm chi t hc hr hs h2

end
end PaperIII.Edge71
