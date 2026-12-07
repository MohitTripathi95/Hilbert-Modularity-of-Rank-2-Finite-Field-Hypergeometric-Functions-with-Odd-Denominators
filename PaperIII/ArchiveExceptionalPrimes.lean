import PaperIII.ParallelArithmetic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Track E: actual height-one primes and pairwise finite exceptional
sets. Adapted from the supplied archive FiniteExceptionalPrimes.lean.
One finite set for each pair of coefficient places, not a spurious
finite set valid simultaneously for infinitely many residue characteristics. -/
namespace PaperIII.ArchiveExceptionalPrimes
open NumberField IsDedekindDomain
noncomputable section
variable (F : Type*) [Field F] [NumberField F]

def coefficientExceptional (ell : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {q | (ell : 𝓞 F) ∈ q.asIdeal}

theorem coefficient_exceptional_finite (ell : ℕ) (h : ell ≠ 0) :
    (coefficientExceptional F ell).Finite := by
  have ha : (ell : 𝓞 F) ≠ 0 := by exact_mod_cast h
  simpa only [coefficientExceptional,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using
    Ideal.finite_factors (I := Ideal.span {(ell : 𝓞 F)}) (Ideal.span_singleton_eq_bot.not.mpr ha)

def comparisonBad (B C : Set (HeightOneSpectrum (𝓞 F)))
    (ell0 ell : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  B ∪ C ∪ coefficientExceptional F ell0 ∪ coefficientExceptional F ell

theorem comparison_bad_finite (B C : Set (HeightOneSpectrum (𝓞 F)))
    (hB : B.Finite) (hC : C.Finite) (ell0 ell : ℕ) (h0 : ell0 ≠ 0) (h : ell ≠ 0) :
    (comparisonBad F B C ell0 ell).Finite :=
  ((hB.union hC).union (coefficient_exceptional_finite F ell0 h0)).union
    (coefficient_exceptional_finite F ell h)

theorem good_of_not_mem_comparison (B C : Set (HeightOneSpectrum (𝓞 F)))
    (ell0 ell : ℕ) (q : HeightOneSpectrum (𝓞 F))
    (hq : q ∉ comparisonBad F B C ell0 ell) :
    q ∉ B ∧ q ∉ C ∧ (ell0 : 𝓞 F) ∉ q.asIdeal ∧ (ell : 𝓞 F) ∉ q.asIdeal := by
  simp only [comparisonBad,coefficientExceptional,Set.mem_union,Set.mem_setOf_eq,not_or] at hq
  tauto

end
end PaperIII.ArchiveExceptionalPrimes
