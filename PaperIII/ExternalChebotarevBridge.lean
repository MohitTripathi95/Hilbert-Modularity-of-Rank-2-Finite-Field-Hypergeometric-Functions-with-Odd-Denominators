import CebotarevDensity.Main
import PaperIII.ArithmeticContinuityAndTwists
/-! Conditional port gate: actual external Chebotarev theorem, not a new
axiom. The finite arithmetic extension is explicit. For global absolute
Galois applications the quotient-to-extension and density-one specialization
remain to be supplied. -/
namespace PaperIII.ExternalChebotarevBridge
open NumberField Chebotarev
noncomputable section
variable {K L k : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field k]

theorem frobenius_outside_finite (B : Set (Ideal (𝓞 K))) (hB : B.Finite)
    (g : L ≃ₐ[K] L) :
    ∃ p : Ideal (𝓞 K), p ∉ B ∧ p.IsPrime ∧ UnramifiedIn K L p ∧
      frobeniusClass K L p = ConjClasses.mk g := by
  have hi := infinite_setOf_frobenius_class (K := K) (L := L) (ConjClasses.mk g)
  obtain ⟨p,hp⟩ := (hi.diff hB).nonempty
  exact ⟨p,hp.2,hp.1.1,hp.1.2.1,hp.1.2.2⟩

theorem finite_galois_trace_comparison
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite)
    (ht : ∀ (p : Ideal (𝓞 K)), p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    ∀ g, (r g).trace = (s g).trace := by
  intro g
  obtain ⟨p,hp,hpr,hu,hf⟩ := frobenius_outside_finite B hB g
  exact ht p hp hpr hu g hf

theorem finite_galois_residual_iso
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite) (h2 : (2:k) ≠ 0)
    (ht : ∀ (p : Ideal (𝓞 K)), p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply ComparisonIntegration.rank_two_matrix_charpoly_iso
  intro g
  exact residual_charpoly_of_joint_image_trace r s h2
    (finite_galois_trace_comparison r s B hB ht) g

end
end PaperIII.ExternalChebotarevBridge
