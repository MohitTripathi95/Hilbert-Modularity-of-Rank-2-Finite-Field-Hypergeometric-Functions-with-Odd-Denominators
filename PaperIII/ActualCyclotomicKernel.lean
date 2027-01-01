import PaperIII.ActualQuadraticRestriction
import PaperIII.EdgeBookkeeping
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Identify the common-closure cyclotomic fixing subgroup with the
absolute Galois group used by the Chebotarev bridge. The quotient
character is an actual continuous global quadratic Galois character.
Its Hecke interpretation and the effective residual comparison
are separate obligations. -/
namespace PaperIII.ActualCyclotomicKernel
open ManuscriptFields ActualQuadraticRestriction IntermediateField
noncomputable section

theorem commonClosure (S : IntermediateField ℚ Qbar) :
    IsAlgClosure S Qbar := by
  exact ⟨inferInstance, Algebra.IsAlgebraic.extendScalars
    (algebraMap ℚ S).injective⟩

variable (N : ℕ) [NeZero N]

instance quadraticClosure : IsAlgClosure (quadraticField N) Qbar := by
  change IsAlgClosure (full N) Qbar
  exact commonClosure (full N)

instance realClosure : IsAlgClosure (real N) Qbar :=
  commonClosure (real N)

def kernelToAbsolute :
    (quadraticQuotient N).ker ≃*
      AbsoluteGaloisQuotients.AbsGal (quadraticField N) :=
  (quadraticKernelEquiv N).trans
    (IsAlgClosure.equiv (quadraticField N) Qbar
      (AlgebraicClosure (quadraticField N))).autCongr

def realToAbsolute :
    (Qbar ≃ₐ[real N] Qbar) ≃* AbsoluteGaloisQuotients.AbsGal (real N) :=
  (IsAlgClosure.equiv (real N) Qbar (AlgebraicClosure (real N))).autCongr

theorem quotient_continuous : Continuous (quadraticQuotient N) :=
  InfiniteGalois.restrictNormalHom_continuous (quadraticField N)

def quadraticIntegralCharacter (hN : 2 < N) :
    (Qbar ≃ₐ[real N] Qbar) →* ℤˣ :=
  (EdgeBookkeeping.integerSignCharacter (quadraticQuotient_card N hN)).comp
    (quadraticQuotient N)

theorem quadraticIntegralCharacter_sq (hN : 2 < N) (g : Qbar ≃ₐ[real N] Qbar) :
    quadraticIntegralCharacter N hN g * quadraticIntegralCharacter N hN g = 1 := by
  classical
  change EdgeBookkeeping.integerSignCharacter (quadraticQuotient_card N hN)
      (quadraticQuotient N g) * EdgeBookkeeping.integerSignCharacter
      (quadraticQuotient_card N hN) (quadraticQuotient N g) = 1
  by_cases hg : quadraticQuotient N g = 1 <;>
    simp [EdgeBookkeeping.integerSignCharacter,hg]

theorem quadraticIntegralCharacter_reduction {k : Type*} [Field k]
    (hN : 2 < N) (g : Qbar ≃ₐ[real N] Qbar) :
    Units.map (Int.castRingHom k) (quadraticIntegralCharacter N hN g) =
      FinalDescent.signCharacter (K := k) (quadraticQuotient_card N hN)
        (quadraticQuotient N g) :=
  EdgeBookkeeping.integer_sign_reduces _ _

end
end PaperIII.ActualCyclotomicKernel
