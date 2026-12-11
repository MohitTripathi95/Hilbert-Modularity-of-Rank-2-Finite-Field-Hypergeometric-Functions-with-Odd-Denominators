import PaperIII.ActualEulerGeneralDeck
import PaperIII.PrimitiveRankFourBranch

/-! Actual scheme cohomology character spaces and projected operator traces.
The scheme automorphisms are genuine maps. Smooth proper Euler construction,
comparison, finite dimensionality, Lefschetz traces and arithmetic Frobenius
identification are not asserted by this module. -/
namespace PaperIII.EulerPrimitiveFrobenius
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
noncomputable section

section Linear
variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

def projectedOperator (P F : V →ₗ[L] V) : P.range →ₗ[L] P.range :=
  P.rangeRestrict.comp (F.comp P.range.subtype)

theorem projectedOperator_coe (P F : V →ₗ[L] V)
    (hP : P.comp P = P) (hcomm : P.comp F = F.comp P) (v : P.range) :
    (projectedOperator P F v : V) = F (v : V) := by
  change P (F (v : V)) = F (v : V)
  have hv : P (v : V) = (v : V) := by
    obtain ⟨w,hw⟩ := v.property
    rw [← hw]
    exact congrArg (fun f : V →ₗ[L] V => f w) hP
  have hc := congrArg (fun f : V →ₗ[L] V => f (v : V)) hcomm
  change P (F (v : V)) = F (P (v : V)) at hc
  exact hc.trans (congrArg F hv)

theorem projectedOperator_trace [FiniteDimensional L V] (P F : V →ₗ[L] V) :
    LinearMap.trace L P.range (projectedOperator P F) =
      LinearMap.trace L V (F.comp P) := by
  have h : (F.comp P.range.subtype).comp P.rangeRestrict = F.comp P := by
    ext v
    rfl
  calc
    _ = LinearMap.trace L V ((F.comp P.range.subtype).comp P.rangeRestrict) :=
      LinearMap.trace_comp_comm' (F.comp P.range.subtype) P.rangeRestrict
    _ = _ := by rw [h]
end Linear

section Scheme
variable (X : Scheme) (ell : ℕ) [Fact ell.Prime]
  (L : Type*) [Field L] [Algebra ℚ_[ell] L]

abbrev CoefficientH1 := L ⊗[ℚ_[ell]] X.RationalEllAdicCohomology ell 1

def coefficientAutH1 : Representation L (Aut X)ᵐᵒᵖ (CoefficientH1 X ell L) where
  toFun z := (X.rationalEllAdicCohomologyAutRepresentation ell 1 z).baseChange L
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' z w := by rw [map_mul, LinearMap.baseChange_mul]

variable {G : Type*} [CommGroup G] [Fintype G]

def deckH1 (deck : G →* (Aut X)ᵐᵒᵖ) :
    Representation L G (CoefficientH1 X ell L) :=
  (coefficientAutH1 X ell L).comp deck

def characterSpace (deck : G →* (Aut X)ᵐᵒᵖ) (chi : G →* Lˣ) :
    Submodule L (CoefficientH1 X ell L) :=
  (ArchivePrimitiveProjectors.characterProjector chi (deckH1 X ell L deck)).range

theorem mem_characterSpace (deck : G →* (Aut X)ᵐᵒᵖ) (chi : G →* Lˣ)
    (hcard : (Fintype.card G : L) ≠ 0) (v : CoefficientH1 X ell L) :
    v ∈ characterSpace X ell L deck chi ↔
      ∀ g, deckH1 X ell L deck g v = (chi g : L) • v :=
  ArchivePrimitiveProjectors.projector_range_iff chi (deckH1 X ell L deck) hcard v

theorem characterSpace_rank_two [CharZero L] [DecidableEq G]
    [FiniteDimensional L (CoefficientH1 X ell L)]
    (deck : G →* (Aut X)ᵐᵒᵖ) (chi : G →* Lˣ)
    (hchi : ∃ g, chi g ≠ 1) (hcard : (Fintype.card G : L) ≠ 0)
    (htrace : ∀ g : G, LinearMap.trace L (CoefficientH1 X ell L)
      (deckH1 X ell L deck g) = if g = 1 then 2*(Fintype.card G : L)-2 else -2) :
    Module.finrank L (characterSpace X ell L deck chi) = 2 :=
  PrimitiveRankFourBranch.rank_from_four_branch_traces chi
    (deckH1 X ell L deck) hchi hcard htrace

theorem deck_aut_comm (deck : G →* (Aut X)ᵐᵒᵖ) (a : (Aut X)ᵐᵒᵖ)
    (ha : ∀ g, deck g * a = a * deck g) (g : G) :
    (deckH1 X ell L deck g).comp (coefficientAutH1 X ell L a) =
      (coefficientAutH1 X ell L a).comp (deckH1 X ell L deck g) := by
  change coefficientAutH1 X ell L (deck g) * coefficientAutH1 X ell L a =
    coefficientAutH1 X ell L a * coefficientAutH1 X ell L (deck g)
  rw [← map_mul, ← map_mul, ha g]

theorem characterProjector_aut_comm (deck : G →* (Aut X)ᵐᵒᵖ)
    (chi : G →* Lˣ) (a : (Aut X)ᵐᵒᵖ) (ha : ∀ g, deck g * a = a * deck g) :
    (ArchivePrimitiveProjectors.characterProjector chi (deckH1 X ell L deck)).comp
        (coefficientAutH1 X ell L a) =
      (coefficientAutH1 X ell L a).comp
        (ArchivePrimitiveProjectors.characterProjector chi (deckH1 X ell L deck)) :=
  ArchivePrimitiveProjectors.projector_comm chi (deckH1 X ell L deck)
    (coefficientAutH1 X ell L a) (deck_aut_comm X ell L deck a ha)

end Scheme
end
end PaperIII.EulerPrimitiveFrobenius
