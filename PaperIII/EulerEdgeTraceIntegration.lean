import PaperIII.ActualEuler
import PaperIII.FrobeniusComparison

/-! Arithmetic edge integration for proposition 19 and lemma 37.
The finite fields and actual multiplicative characters can vary with
the Frobenius prime. Both Euler traces are reduced through ONE common
coefficient prime and then embedded into the common residue field.
Only the arithmetic motivic-trace identifications and Frobenius
coverage remain external hypotheses of this comparison. -/
namespace PaperIII.EulerEdgeTraceIntegration
open Matrix
attribute [local instance] Ideal.Quotient.field
noncomputable section
variable {G R k : Type*} [Group G] [CommRing R] [Field k]
variable {F : G → Type*} [∀ g, Field (F g)] [∀ g, Fintype (F g)]

theorem common_prime_euler_trace
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (P : Ideal R) [P.IsMaximal] (red : (R ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : R) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    (chi : ∀ g, MulChar (F g) R) (t : ∀ g, F g)
    (hc : ∀ g ∈ S, chi g ^ (ell^a*d) = 1)
    (hr : ∀ g ∈ S, (r g).trace =
      red (Ideal.Quotient.mk P (actualEulerT (chi g ^ m) (t g))))
    (hs : ∀ g ∈ S, (s g).trace =
      red (Ideal.Quotient.mk P (actualEulerT ((chi g ^ (ell^a))^b) (t g)))) :
    ∀ g ∈ S, (r g).trace = (s g).trace := by
  intro g hg
  rw [hr g hg,hs g hg,
    actualEulerT_mod_prime (chi g) ell a d m b hell (hc g hg) hm P hP (t g)]

theorem common_prime_euler_charpoly
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (S : Set G)
    (P : Ideal R) [P.IsMaximal] (red : (R ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : R) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    (chi : ∀ g, MulChar (F g) R) (t : ∀ g, F g)
    (hc : ∀ g ∈ S, chi g ^ (ell^a*d) = 1)
    (hr : ∀ g ∈ S, (r g).trace =
      red (Ideal.Quotient.mk P (actualEulerT (chi g ^ m) (t g))))
    (hs : ∀ g ∈ S, (s g).trace =
      red (Ideal.Quotient.mk P (actualEulerT ((chi g ^ (ell^a))^b) (t g))))
    (h2 : (2:k) ≠ 0)
    (hcover : ∀ g : G, ∃ f ∈ S, ∃ h : G,
      r g = r (h*f*h⁻¹) ∧ s g = s (h*f*h⁻¹)) :
    ∀ g, (r g).charpoly = (s g).charpoly :=
  residual_charpoly_of_frobenius_coverage r s S h2 hcover
    (common_prime_euler_trace r s S P red ell a d m b hell hP hm chi t hc hr hs)

end
end PaperIII.EulerEdgeTraceIntegration
