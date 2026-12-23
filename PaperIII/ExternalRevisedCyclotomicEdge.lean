import PaperIII.ExternalEulerSemisimplification
import PaperIII.CyclotomicEulerEdge

/-! Revised Lemma 7.1: actual absolute Galois group of the cyclotomic
field and the quadratic kernel, at a single common coefficient prime.
Cofinite arithmetic Euler trace identities supply the comparison; the
geometric identification of these effective representations is outstanding. -/
namespace PaperIII.ExternalRevisedCyclotomicEdge
open NumberField ManuscriptFields ActualQuadraticRestriction ActualCyclotomicKernel
open AbsoluteGaloisQuotients ExternalChebotarevBridge ExternalEulerSemisimplification
open ArithmeticContinuityAndTwists
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 7000000
local instance cyclotomicNumberField (N : ℕ) [NeZero N] : NumberField (quadraticField N) := by
  change NumberField (full N)
  exact ⟨⟩
variable (N : ℕ) [NeZero N] {k E : Type*} [Field k] [IsAlgClosed k]
  [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
  [Field E] [NumberField E]

abbrev cyclotomicRestriction (r : (Qbar ≃ₐ[real N] Qbar) →* Matrix (Fin 2) (Fin 2) k) :
    AbsGal (quadraticField N) →* Matrix (Fin 2) (Fin 2) k :=
  r.comp ((quadraticQuotient N).ker.subtype.comp (kernelToAbsolute N).symm.toMonoidHom)

theorem actual_cyclotomic_edge_from_cofinite_euler
    (hN : 2 < N)
    (r s : (Qbar ≃ₐ[real N] Qbar) →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (show Representation k (quadraticQuotient N).ker
      (Fin 2 → k) from (FinalOddness.matrixRep r).comp (quadraticQuotient N).ker.subtype)]
    [Representation.IsSemisimpleRepresentation (show Representation k (quadraticQuotient N).ker
      (Fin 2 → k) from (FinalOddness.matrixRep s).comp (quadraticQuotient N).ker.subtype)]
    (P : Ideal (𝓞 E)) [P.IsMaximal] (red : (𝓞 E ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : 𝓞 E) ∈ P)
    (hblock : N = ell^a*d) (hm : m % d = (ell^a*b) % d)
    (bad : Set (Ideal (𝓞 (quadraticField N)))) (hbad : bad.Finite)
    (F : Ideal (𝓞 (quadraticField N)) → Type*) [∀ p, Field (F p)] [∀ p, Fintype (F p)]
    (chi : ∀ p, MulChar (F p) (𝓞 E)) (t : ∀ p, F p)
    (hc : ∀ p ∉ bad, p.IsPrime → chi p ^ N = 1)
    (hr : ∀ p ∉ bad, p.IsPrime → HasUnramifiedTrace (cyclotomicRestriction N r) p
      (red (Ideal.Quotient.mk P (actualEulerT (chi p ^ m) (t p)))))
    (hs : ∀ p ∉ bad, p.IsPrime → HasUnramifiedTrace (cyclotomicRestriction N s) p
      (red (Ideal.Quotient.mk P (actualEulerT ((chi p ^ (ell^a))^b) (t p)))))
    (h2 : (2:k) ≠ 0) (hrt : Continuous (cyclotomicRestriction N r))
    (hst : Continuous (cyclotomicRestriction N s)) :
    ∃ (δ : (Qbar ≃ₐ[real N] Qbar) →* kˣ)
      (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)),
      (δ = 1 ∨ δ = (FinalDescent.signCharacter (K := k)
        (quadraticQuotient_card N hN)).comp (quadraticQuotient N)) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        (δ g:k) • e (FinalOddness.matrixRep s g v) := by
  let q := quadraticQuotient N
  let u := (kernelToAbsolute N).symm
  let R := cyclotomicRestriction N r
  let T := cyclotomicRestriction N s
  have he := DenseFrobeniusPromotion.dense_class_functions (chosenFrobeniusSet badᶜ)
    (chosen_frobenius_dense _ (cofinite_dirichlet_density bad hbad))
    (fun g => (R g).trace) (fun g => (T g).trace)
    (continuous_matrix_trace R hrt) (continuous_matrix_trace T hst)
    (fun x h => matrix_rep_trace_conj R x h)
    (fun x h => matrix_rep_trace_conj T x h)
    (by
      rintro g ⟨p,hp,hpr,rfl⟩
      have hcp := hc p hp hpr
      rw [hblock] at hcp
      rw [unramified_trace_eq_arithmetic R p hpr _ (hr p hp hpr),
        unramified_trace_eq_arithmetic T p hpr _ (hs p hp hpr),
        actualEulerT_mod_prime (chi p) ell a d m b hell hcp hm P hP (t p)])
  have htrace : ∀ g : q.ker, (r.comp q.ker.subtype g).trace =
      (s.comp q.ker.subtype g).trace := by
    intro g
    obtain ⟨f,hf⟩ := u.surjective g
    subst g
    exact congrFun he f
  have hp := residual_charpoly_of_joint_image_trace
    (r.comp q.ker.subtype) (s.comp q.ker.subtype) h2 htrace
  apply EdgeDescentAssembly.edge_from_restriction_coefficients q
    (quadraticQuotient_surjective N) (quadraticQuotient_card N hN)
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) (by simp)
  · intro g
    change (FinalOddness.matrixRep r).character g.val =
      (FinalOddness.matrixRep s).character g.val
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    exact htrace g
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using hh

end
end PaperIII.ExternalRevisedCyclotomicEdge
