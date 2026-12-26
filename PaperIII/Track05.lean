import PaperIII.GaussNormalization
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

namespace PaperIII.Mixed31

-- The inverse of the open Jacobi substitution is forced by the first
-- coordinate. The equation for the second coordinate follows from the
-- curve equation, so the substitution misses no open rational points.
theorem jacobi_substitution_unique {F : Type*} [Field F] (t x y : F)
    (hx0 : x ≠ 0) (hx1 : 1-x ≠ 0)
    (h : t*x*y = (1-x)*(1-y)) :
    ∃! u : F, u ≠ 0 ∧ 1-u ≠ 0 ∧ 1-t*u ≠ 0 ∧
      x = -u/(1-u) ∧ y = 1/(1-t*u) := by
  let u : F := -x/(1-x)
  have hxu : u*(1-x) = -x := by
    dsimp [u]
    exact div_mul_cancel₀ _ hx1
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hxu
    apply hx0
    linear_combination hxu
  have hu1 : 1-u ≠ 0 := by
    intro hz
    have e : u = 1 := by linear_combination -hz
    rw [e] at hxu
    have bad : (1 : F) = 0 := by linear_combination hxu
    exact one_ne_zero bad
  have hx' : x*(1-u) = -u := by linear_combination hxu
  have hy' : y*(1-t*u) = 1 := by
    apply mul_left_cancel₀ hx1
    linear_combination h - t*y*hxu
  have hut : 1-t*u ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hy'
    exact zero_ne_one hy'
  refine ⟨u, ⟨hu0,hu1,hut,(eq_div_iff hu1).2 hx',(eq_div_iff hut).2 hy'⟩, ?_⟩
  rintro v ⟨_,hv1,_,hvx,_⟩
  have hv' := (eq_div_iff hv1).1 hvx
  apply mul_right_cancel₀ hx1
  calc
    v*(1-x) = -x := by linear_combination hv'
    _ = u*(1-x) := hxu.symm

end PaperIII.Mixed31

namespace PaperIII.Mixed31

-- Reindex the actual open Jacobi character weights, not merely a
-- postulated bijection. The Gauss expansion and the omitted terms
-- of the full character sum are separate obligations.
abbrev JacobiParameter {F : Type*} [Field F] (t : F) :=
  {u : F // u ≠ 0 ∧ 1-u ≠ 0 ∧ 1-t*u ≠ 0}

abbrev JacobiPoint {F : Type*} [Field F] (t : F) :=
  {p : F × F // p.1 ≠ 0 ∧ 1-p.1 ≠ 0 ∧
    t*p.1*p.2 = (1-p.1)*(1-p.2)}

def jacobiPointMap {F : Type*} [Field F] (t : F)
    (u : JacobiParameter t) : JacobiPoint t := by
  have hu := u.property.2.1
  have ht := u.property.2.2
  have hx : 1 - -u.val/(1-u.val) = 1/(1-u.val) := by
    field_simp <;> ring
  exact ⟨(-u.val/(1-u.val),1/(1-t*u.val)),
    div_ne_zero (neg_ne_zero.mpr u.property.1) hu,
    by
      change 1 - -u.val/(1-u.val) ≠ 0
      rw [hx]
      exact div_ne_zero one_ne_zero hu,
    (jacobi_substitution t u.val hu ht).1⟩

noncomputable def jacobiPointEquiv {F : Type*} [Field F] (t : F) :
    JacobiParameter t ≃ JacobiPoint t :=
  Equiv.ofBijective (jacobiPointMap t) (by
    constructor
    · intro u v huv
      apply Subtype.ext
      have eqx := congrArg (fun p : JacobiPoint t => p.val.1) huv
      change -u.val/(1-u.val) = -v.val/(1-v.val) at eqx
      have hc := (div_eq_div_iff u.property.2.1 v.property.2.1).mp eqx
      linear_combination -hc
    · intro p
      obtain ⟨u,hu,_⟩ := jacobi_substitution_unique t p.val.1 p.val.2
        p.property.1 p.property.2.1 p.property.2.2
      refine ⟨⟨u,hu.1,hu.2.1,hu.2.2.1⟩,?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hu.2.2.2.1.symm
      · exact hu.2.2.2.2.symm)

open scoped Classical in
theorem jacobi_open_weight_sum {F R : Type*} [Field F] [Fintype F]
    [AddCommMonoid R] (t : F) (W : F → F → R) :
    (∑ p : JacobiPoint t, W (p.val.1/p.val.2)
        ((1-p.val.2)/(1-p.val.1))) =
    ∑ u : JacobiParameter t, W (-(u.val*(1-t*u.val)/(1-u.val)))
        (-(t*u.val*(1-u.val)/(1-t*u.val))) := by
  symm
  apply Fintype.sum_equiv (jacobiPointEquiv t)
  intro u
  have h := jacobi_substitution t u.val u.property.2.1 u.property.2.2
  change W (-(u.val*(1-t*u.val)/(1-u.val)))
      (-(t*u.val*(1-u.val)/(1-t*u.val))) =
    W ((-u.val/(1-u.val))/(1/(1-t*u.val)))
      ((1-1/(1-t*u.val))/(1 - -u.val/(1-u.val)))
  exact congrArg₂ W h.2.1.symm h.2.2.symm

end PaperIII.Mixed31

namespace PaperIII.Mixed31
noncomputable section
open scoped Classical
variable {F K : Type*} [Field F] [Fintype F] [Field K]

-- Apply the sign cancellation to the two actual multiplicative characters.
theorem jacobi_character_sum (t : F) (A C : MulChar F K)
    (n m : ℕ) (hn : Odd n) (hm : Odd m) (ha : A^n = 1) (hc : C^m = 1) :
    (∑ p : JacobiPoint t, A (p.val.1 / p.val.2) *
      C ((1-p.val.2)/(1-p.val.1))) =
    ∑ u : JacobiParameter t, A (u.val*(1-t*u.val)/(1-u.val)) *
      C (t*u.val*(1-u.val)/(1-t*u.val)) := by
  have negA (x : F) : A (-x) = A x := by
    rw [← neg_one_mul x, map_mul, odd_order_character_neg_one A n hn ha, one_mul]
  have negC (x : F) : C (-x) = C x := by
    rw [← neg_one_mul x, map_mul, odd_order_character_neg_one C m hm hc, one_mul]
  simpa only [negA,negC] using
    (jacobi_open_weight_sum t (fun x y => A x * C y))

variable [Fintype (MulChar F K)]

-- The normalization is symmetric even when exactly one character is trivial.
def mixedEuler (A C : MulChar F K) (ψ : AddChar F K) (t : F) : K :=
  (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) *
    ((∑ χ : MulChar F K,
      (gaussSum (A*χ) ψ * gaussSum (A⁻¹*χ) ψ *
       gaussSum (C⁻¹*χ⁻¹) ψ * gaussSum (C*χ⁻¹) ψ) /
      (gaussSum A ψ * gaussSum A⁻¹ ψ * gaussSum C ψ * gaussSum C⁻¹ ψ) * χ t) /
      (1-(Fintype.card F : K)))

theorem mixedEuler_inversion (A C : MulChar F K) (ψ : AddChar F K) (t : F) :
    mixedEuler A C ψ t = mixedEuler C A ψ t⁻¹ := by
  unfold mixedEuler
  have scale : (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) =
      (if C ≠ 1 ∧ A ≠ 1 then (Fintype.card F : K) else 1) := by
    by_cases ha : A = 1 <;> by_cases hc : C = 1 <;> simp [ha,hc]
  rw [scale]
  apply congrArg (fun z : K =>
    (if C ≠ 1 ∧ A ≠ 1 then (Fintype.card F : K) else 1) * z)
  apply congrArg (fun z : K => z / (1-(Fintype.card F : K)))
  apply Fintype.sum_equiv (Equiv.inv (MulChar F K))
  intro χ
  have hi : Equiv.inv (MulChar F K) χ = χ⁻¹ := rfl
  simp only [hi, inv_inv, MulChar.inv_apply']
  have hd : gaussSum C ψ * gaussSum C⁻¹ ψ * gaussSum A ψ * gaussSum A⁻¹ ψ =
      gaussSum A ψ * gaussSum A⁻¹ ψ * gaussSum C ψ * gaussSum C⁻¹ ψ := by ring
  rw [hd]
  ring

end
end PaperIII.Mixed31
