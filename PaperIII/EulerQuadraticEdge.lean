import PaperIII.EulerEdgeTraceIntegration
import PaperIII.EdgeDescentAssembly
import PaperIII.ArithmeticContinuityAndTwists
/-! Connect actual Euler congruences at the common prime to the
quadratic descent ambiguity. The remaining arithmetic premises are
explicit: actual motivic Euler trace identifications, arithmetic
coverage, and Hecke-character algebraization. -/
namespace PaperIII.EulerQuadraticEdge
open Matrix
attribute [local instance] Ideal.Quotient.field
noncomputable section
variable {G Q R k : Type*} [Group G] [Group Q] [CommRing R] [Field k] [IsAlgClosed k]

theorem edge_euler_to_quadratic
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep r).comp q.ker.subtype)]
    [Representation.IsSemisimpleRepresentation (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep s).comp q.ker.subtype)]
    (S : Set q.ker) (P : Ideal R) [P.IsMaximal] (red : (R ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell:R) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    {F : q.ker → Type*} [∀ g, Field (F g)] [∀ g, Fintype (F g)]
    (chi : ∀ g, MulChar (F g) R) (t : ∀ g, F g)
    (hc : ∀ g ∈ S, chi g ^ (ell^a*d) = 1)
    (hr : ∀ g ∈ S, (r g.val).trace =
      red (Ideal.Quotient.mk P (actualEulerT (chi g ^ m) (t g))))
    (hs : ∀ g ∈ S, (s g.val).trace =
      red (Ideal.Quotient.mk P (actualEulerT ((chi g ^ (ell^a))^b) (t g))))
    (h2 : (2:k) ≠ 0)
    (hcover : ∀ g : q.ker, ∃ f ∈ S, ∃ h : q.ker,
      r g.val = r ((h*f*h⁻¹ : q.ker).val) ∧
      s g.val = s ((h*f*h⁻¹ : q.ker).val)) :
    ∃ (delta : G →* kˣ) (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)),
      (delta = 1 ∨ delta = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        (delta g:k) • e (FinalOddness.matrixRep s g v) := by
  have hp := EulerEdgeTraceIntegration.common_prime_euler_charpoly
    (r.comp q.ker.subtype) (s.comp q.ker.subtype) S P red ell a d m b hell hP hm
    chi t hc hr hs h2 hcover
  apply EdgeDescentAssembly.edge_from_restriction_coefficients q hq hQ
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) (by simp)
  · intro g
    change (FinalOddness.matrixRep r).character g.val =
      (FinalOddness.matrixRep s).character g.val
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    have hh := hp g
    change (r g.val).charpoly = (s g.val).charpoly at hh
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,hh]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using hh

end
end PaperIII.EulerQuadraticEdge
