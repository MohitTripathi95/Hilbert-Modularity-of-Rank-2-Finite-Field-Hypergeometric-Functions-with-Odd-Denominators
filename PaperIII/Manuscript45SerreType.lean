import PaperIII.AbsoluteGaloisQuotients
import PaperIII.AbsoluteRankTwoSchur
import Mathlib.Data.Complex.Basic

/-! Register 45: the Serre-type definition in the manuscript.
A complex conjugation at a real embedding is represented by its
action on an embedding of the actual algebraic closure into C.
The definition applies in every characteristic, including 2. -/
namespace PaperIII.Manuscript45SerreType
noncomputable section
variable {K k : Type*} [Field K] [NumberField K] [Field k]

def IsComplexConjugationAt (v : K →+* ℝ)
    (c : AbsoluteGaloisQuotients.AbsGal K) : Prop :=
  ∃ i : AlgebraicClosure K →+* ℂ,
    (∀ a : K, i (algebraMap K (AlgebraicClosure K) a) = (v a : ℂ)) ∧
      ∀ x : AlgebraicClosure K, i (c x) = star (i x)

theorem complex_conjugation_sq (v : K →+* ℝ)
    (c : AbsoluteGaloisQuotients.AbsGal K) (hc : IsComplexConjugationAt v c) :
    c*c = 1 := by
  obtain ⟨i,_,hi⟩ := hc
  ext x
  apply i.injective
  change i (c (c x)) = i x
  rw [hi,hi,star_star]

variable [Finite k] [TopologicalSpace k] [DiscreteTopology k]

def SerreType (r : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k) : Prop :=
  Continuous r ∧ AbsoluteRankTwoSchur.AbsolutelyIrreducible r ∧
    ∀ (v : K →+* ℝ) (c : AbsoluteGaloisQuotients.AbsGal K),
      IsComplexConjugationAt v c → (r c).det = -1

end
end PaperIII.Manuscript45SerreType
