import PaperIII.Manuscript37CommonPrime
import PaperIII.Manuscript20LatticeCompletion

/-! Connect actual reductions at one common coefficient prime to the
already verified residual quadratic descent. The common irreducible
semisimplification is precisely the outstanding geometric input
from Proposition 19; it is not manufactured here. -/
namespace PaperIII.Manuscript37EdgeIntegration
open NumberField Manuscript37CommonPrime RankTwoSemisimplification
noncomputable section
attribute [local instance] Ideal.Quotient.field

variable {E H C : Type*} [Field E] [NumberField E] [Field H] [NumberField H]
  [Field C] [NumberField C] [Algebra E C] [Algebra H C]
variable (P : Ideal (𝓞 C)) [P.IsMaximal]

/-- The actual common residue-field algebraic closure. -/
abbrev CommonResidue := AlgebraicClosure (𝓞 C ⧸ P)

def commonReduction :
    𝓞 E →+* CommonResidue P :=
  (algebraMap (𝓞 C ⧸ P) (CommonResidue P)).comp
    ((commonResidueEmbedding (E := E) P).comp
      (Ideal.Quotient.mk (restrictedPrime (E := E) P)))

theorem common_reduction_factors :
    commonReduction (E := E) P =
      (algebraMap (𝓞 C ⧸ P) (CommonResidue P)).comp
        ((Ideal.Quotient.mk P).comp (algebraMap (𝓞 E) (𝓞 C))) := by
  unfold commonReduction
  rw [common_residue_square]

variable {G Q : Type*} [Group G] [Group Q]

def commonResidualRep (r : G →* Matrix (Fin 2) (Fin 2) (𝓞 E)) :
    Representation (CommonResidue P) G (Fin 2 → CommonResidue P) :=
  FinalOddness.matrixRep
    (Manuscript38.reductionRepresentation (commonReduction P) r)

/-- Use the same coefficient prime for both reductions, then apply
the verified quadratic descent and integral sign lift. -/
theorem common_prime_edge_descent
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (r : G →* Matrix (Fin 2) (Fin 2) (𝓞 E))
    (s : G →* Matrix (Fin 2) (Fin 2) (𝓞 H))
    (tau : Representation (CommonResidue P) q.ker (Fin 2 → CommonResidue P))
    [Representation.IsIrreducible tau]
    (hr : IsSemisimplification ((commonResidualRep P r).comp q.ker.subtype) tau)
    (hs : IsSemisimplification ((commonResidualRep P s).comp q.ker.subtype) tau) :
    ∃ (chi : G →* (CommonResidue P)ˣ) (eta : G →* ℤˣ)
      (e : (Fin 2 → CommonResidue P) ≃ₗ[CommonResidue P] (Fin 2 → CommonResidue P)),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := CommonResidue P) hQ).comp q) ∧
      (∀ g, eta g * eta g = 1) ∧
      (∀ g, Units.map (Int.castRingHom (CommonResidue P)) (eta g) = chi g) ∧
      (∀ g v, commonResidualRep P r g (e v) =
        (chi g : CommonResidue P) • e (commonResidualRep P s g v)) :=
  EdgeBookkeeping.edge_descent_and_integral_lift q hq hQ
    (commonResidualRep P r) (commonResidualRep P s) tau hr hs

end
end PaperIII.Manuscript37EdgeIntegration
