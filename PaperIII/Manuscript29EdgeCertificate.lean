import PaperIII.ActualQuadraticRestriction
import PaperIII.AbsoluteRankTwoSchur
import PaperIII.Manuscript37CommonPrime

/-! Definition 29, for a supplied specialized residual representation
at the specified coefficient prime. The domain of the restriction is
the actual fixing subgroup of K_N(zeta_ell) in a common algebraic closure.
This definition makes no assertion that a particular specialization
has been computed, or that its residual representation is irreducible. -/
namespace PaperIII.Manuscript29EdgeCertificate
open ManuscriptFields IntermediateField NumberField
noncomputable section
attribute [local instance] Ideal.Quotient.field

variable (N ell : ℕ) [NeZero N] [NeZero ell]

abbrev cyclotomicEdgeField : IntermediateField (real N) Qbar :=
  IntermediateField.adjoin (real N) ({zeta ell} : Set Qbar)

abbrev edgeGaloisSubgroup : Subgroup (Qbar ≃ₐ[real N] Qbar) :=
  (cyclotomicEdgeField N ell).fixingSubgroup

def edgeGaloisEquiv :
    edgeGaloisSubgroup N ell ≃* (Qbar ≃ₐ[cyclotomicEdgeField N ell] Qbar) :=
  IntermediateField.fixingSubgroupEquiv (cyclotomicEdgeField N ell)

variable {E : Type*} [Field E] [NumberField E]
variable (P : Ideal (𝓞 E)) [P.IsMaximal]

abbrev ResidueClosure := AlgebraicClosure (𝓞 E ⧸ P)

abbrev SpecializedResidualRep :=
  (Qbar ≃ₐ[real N] Qbar) →* Matrix (Fin 2) (Fin 2) (ResidueClosure P)

/-- The coefficient prime, hence its chosen residue field and its
algebraic closure, are explicit. The representation argument is the
specified residual effective fibre; this is a predicate on it, not a
construction of the fibre from its numerator or parameter. -/
def EdgewiseIrreducible (r : SpecializedResidualRep N P) : Prop :=
  Representation.IsIrreducible (FinalOddness.matrixRep
    (r.comp (edgeGaloisSubgroup N ell).subtype))

end
end PaperIII.Manuscript29EdgeCertificate
