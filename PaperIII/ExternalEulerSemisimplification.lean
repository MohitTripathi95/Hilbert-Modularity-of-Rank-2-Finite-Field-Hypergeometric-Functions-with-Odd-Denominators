import PaperIII.ExternalChebotarevBridge
import PaperIII.DenseEulerResidualComparison

/-! Proposition 19 with chosen arithmetic Frobenius and actual
Chebotarev, for residual inputs before taking semisimplification.
Only the actual geometric Euler trace comparison remains an input
at the good arithmetic primes. -/
namespace PaperIII.ExternalEulerSemisimplification
open NumberField AbsoluteGaloisQuotients ExternalChebotarevBridge Chebotarev
open RankTwoSemisimplification DenseEulerResidualComparison
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
variable {K k : Type*} [Field K] [NumberField K] [Field k]
  [TopologicalSpace k] [T2Space k] [ContinuousAdd k]

def chosenFrobeniusSet (D : Set (Ideal (𝓞 K))) : Set (AbsGal K) :=
  {g | ∃ p ∈ D, p.IsPrime ∧ g = chosenArithmeticFrobenius p}

theorem chosen_frobenius_dense (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1) :
    Dense (DenseFrobeniusPromotion.conjugates (chosenFrobeniusSet D)) := by
  apply actual_absolute_galois_density (chosenFrobeniusSet D) D hD
  intro j p hp hpr hu
  exact ⟨chosenArithmeticFrobenius p,⟨p,hp,hpr,rfl⟩,
    chosen_arithmetic_frobenius_spec p hpr j hu⟩

theorem euler_comparison_after_semisimplification
    {E : Type*} [Field E] [NumberField E]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    (P : Ideal (𝓞 E)) [P.IsMaximal] (red : ((𝓞 E) ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : 𝓞 E) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    (F : Ideal (𝓞 K) → Type*) [∀ p, Field (F p)] [∀ p, Fintype (F p)]
    (chi : ∀ p, MulChar (F p) (𝓞 E)) (t : ∀ p, F p)
    (hc : ∀ p ∈ D, p.IsPrime → chi p ^ (ell^a*d) = 1)
    (hr : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace r p (red (Ideal.Quotient.mk P (actualEulerT (chi p ^ m) (t p)))))
    (hs : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace s p
        (red (Ideal.Quotient.mk P (actualEulerT ((chi p ^ (ell^a))^b) (t p)))))
    (h2 : (2:k) ≠ 0) (hrt : Continuous r) (hst : Continuous s) :
    ∃ rr ss : AbsGal K →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification (FinalOddness.matrixRep r) (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep s) (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  apply compare_unsemisimplified_inputs r s
  apply dense_residual_coefficients r s (chosenFrobeniusSet D)
    (chosen_frobenius_dense D hD) h2 hrt hst
  rintro g ⟨p,hp,hpr,rfl⟩
  rw [unramified_trace_eq_arithmetic r p hpr _ (hr p hp hpr),
    unramified_trace_eq_arithmetic s p hpr _ (hs p hp hpr),
    actualEulerT_mod_prime (chi p) ell a d m b hell (hc p hp hpr) hm P hP (t p)]

end
end PaperIII.ExternalEulerSemisimplification
