import PaperIII.EulerWeightedTrace
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Actual automorphisms of the scheme commuting with its deck group
act on the cohomological character space. Their trace is the verified
weighted trace on the full cohomology. The geometric Frobenius and
Lefschetz identification on the actual smooth proper model is still
a separate obligation. -/
namespace PaperIII.EulerCharacterCohomologyAction
open AlgebraicGeometry CategoryTheory
open ArchivePrimitiveProjectors EulerPrimitiveFrobenius EulerWeightedTrace
noncomputable section
variable (X : Scheme) (ell : ℕ) [Fact ell.Prime]
  (L : Type*) [Field L] [Algebra ℚ_[ell] L]
variable {G : Type*} [CommGroup G] [Fintype G]
variable (deck : G →* (Aut X)ᵐᵒᵖ) (chi : G →* Lˣ)

abbrev DeckCentralizer : Subgroup (Aut X)ᵐᵒᵖ :=
  Subgroup.centralizer (Set.range deck)

theorem centralizer_comm (a : DeckCentralizer X deck) (g : G) :
    deck g * (a : (Aut X)ᵐᵒᵖ) = (a : (Aut X)ᵐᵒᵖ) * deck g :=
  Subgroup.mem_centralizer_iff.mp a.property _ ⟨g,rfl⟩

def characterOperator (a : DeckCentralizer X deck) :
    characterSpace X ell L deck chi →ₗ[L] characterSpace X ell L deck chi :=
  projectedOperator (characterProjector chi (deckH1 X ell L deck))
    (coefficientAutH1 X ell L a)

theorem character_operator_coe
    (hcard : (Fintype.card G : L) ≠ 0) (a : DeckCentralizer X deck)
    (v : characterSpace X ell L deck chi) :
    (characterOperator X ell L deck chi a v : CoefficientH1 X ell L) =
      coefficientAutH1 X ell L a (v : CoefficientH1 X ell L) :=
  projectedOperator_coe _ _
    (projector_idempotent chi (deckH1 X ell L deck) hcard)
    (characterProjector_aut_comm X ell L deck chi a (centralizer_comm X deck a)) v

def characterRepresentation (hcard : (Fintype.card G : L) ≠ 0) :
    Representation L (DeckCentralizer X deck) (characterSpace X ell L deck chi) where
  toFun := characterOperator X ell L deck chi
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (characterOperator X ell L deck chi 1 v : CoefficientH1 X ell L) = v.val
    rw [character_operator_coe X ell L deck chi hcard]
    change coefficientAutH1 X ell L 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (characterOperator X ell L deck chi (a*b) v : CoefficientH1 X ell L) =
      (characterOperator X ell L deck chi a (characterOperator X ell L deck chi b v) :
        CoefficientH1 X ell L)
    simp only [character_operator_coe X ell L deck chi hcard]
    change coefficientAutH1 X ell L ((a : (Aut X)ᵐᵒᵖ)*(b : (Aut X)ᵐᵒᵖ)) v.val =
      coefficientAutH1 X ell L a (coefficientAutH1 X ell L b v.val)
    rw [map_mul]
    rfl

theorem character_representation_trace
    [FiniteDimensional L (CoefficientH1 X ell L)]
    (hcard : (Fintype.card G : L) ≠ 0) (a : DeckCentralizer X deck) :
    LinearMap.trace L (characterSpace X ell L deck chi)
      (characterRepresentation X ell L deck chi hcard a) =
      (Fintype.card G : L)⁻¹ *
        ∑ g : G, (chi g : L)⁻¹ * LinearMap.trace L (CoefficientH1 X ell L)
          ((coefficientAutH1 X ell L a).comp (deckH1 X ell L deck g)) :=
  weighted_trace chi (deckH1 X ell L deck) (coefficientAutH1 X ell L a)

end
end PaperIII.EulerCharacterCohomologyAction
