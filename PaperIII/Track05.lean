import PaperIII.CharacterReduction
import PaperIII.EulerCharacterCohomologyAction
import PaperIII.CyclotomicEulerEdge
import PaperIII.EulerOpenPointRealization

-- Euler congruences | 2.7, 3.1, 3.3, 3.4, 3.5, 3.6, 3.7, 3.8
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Mixed31

theorem jacobi_substitution {F : Type*} [Field F] (t u : F)
    (hu : 1-u ≠ 0) (ht : 1-t*u ≠ 0) :
    let x := -u/(1-u)
    let y := 1/(1-t*u)
    t*x*y = (1-x)*(1-y) ∧ x/y = -(u*(1-t*u)/(1-u)) ∧
      (1-y)/(1-x) = -(t*u*(1-u)/(1-t*u)) := by
  have hx : 1 - -u/(1-u) = 1/(1-u) := by field_simp <;> ring
  dsimp only
  rw [hx]
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

-- Reduction works summand by summand, including an initially trivial
-- character. The finite set need not have three distinct omissions.
theorem mixed_reduction {I R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (p a b : ℕ) [Fact p.Prime] [CharP k p]
    (D : Finset I) (A C u v : I → R)
    (hu : ∀ i ∈ D, u i ^ (p^a) = 1) (hv : ∀ i ∈ D, v i ^ (p^b) = 1) :
    red (-(∑ i ∈ D, (A i * u i) * (C i * v i))) = red (-(∑ i ∈ D, A i * C i)) := by
  rw [map_neg,map_neg,map_sum,map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := primePowerRoot_eq_one p a (red (u i)) (by rw [← map_pow,hu i hi,map_one])
  have h2 := primePowerRoot_eq_one p b (red (v i)) (by rw [← map_pow,hv i hi,map_one])
  simp only [map_mul,h1,h2,mul_one]

end PaperIII.Mixed31

namespace PaperIII.Mixed37
open EulerCharacterCohomologyAction
open AlgebraicGeometry CategoryTheory
open ArchivePrimitiveProjectors EulerPrimitiveFrobenius EulerWeightedTrace
noncomputable section
variable (X : Scheme) (ell : ℕ) [Fact ell.Prime]
  (L : Type*) [Field L] [Algebra ℚ_[ell] L]
variable {G : Type*} [CommGroup G] [Fintype G]
variable (deck : G →* (Aut X)ᵐᵒᵖ) (chi : G →* Lˣ)


-- The two constant cohomology terms cancel on a nontrivial character.
theorem inverse_weight_sum {K : Type*} [Field K] (χ : G →* Kˣ) (h : G) (hne : (χ h : K) ≠ 1) :
    (∑ g : G, (χ g : K)⁻¹) = 0 := by
  let s := ∑ g : G, (χ g : K)⁻¹
  have hs : s = (χ h : K) * s := by
    unfold s
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change (χ g : K)⁻¹ = (χ h : K) * (χ (h*g) : K)⁻¹
    simp [map_mul,mul_inv_rev,mul_comm]
  exact (mul_eq_zero.mp (show ((χ h : K)-1)*s = 0 by
    rw [sub_mul,one_mul,← hs,sub_self])).resolve_left (sub_ne_zero.mpr hne)

-- Fixed point counts enter via the full H1 trace, not an assumed
-- formula on the desired isotypic summand.
theorem character_trace_of_counts
    [FiniteDimensional L (CoefficientH1 X ell L)]
    (hcard : (Fintype.card G : L) ≠ 0) (a : DeckCentralizer X deck)
    (h : G) (hne : (chi h : L) ≠ 1) (q : L) (count : G → ℕ)
    (fixed : ∀ g, LinearMap.trace L (CoefficientH1 X ell L)
       ((coefficientAutH1 X ell L a).comp (deckH1 X ell L deck g)) =
        (1+q) - (count g : L)) :
    LinearMap.trace L (characterSpace X ell L deck chi)
      (characterRepresentation X ell L deck chi hcard a) =
      -((Fintype.card G : L)⁻¹ * ∑ g : G, (chi g : L)⁻¹ * (count g : L)) := by
  rw [character_representation_trace X ell L deck chi hcard a]
  simp only [fixed,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, inverse_weight_sum chi h hne,zero_mul,zero_sub,mul_neg]

end
end PaperIII.Mixed37
