import Mathlib
import PaperIII.AbsoluteFrobeniusCompactness
import PaperIII.CharacterReduction
import PaperIII.ActualEuler
import PaperIII.AlgebraicTwistPromotion
import PaperIII.RevisedSemisimpleRestriction
import PaperIII.EulerOpenPointRealization
import PaperIII.EulerOpenFrobenius

-- Unconditional modularity | 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.


namespace PaperIII.RevisedModularity

-- MPVT, arXiv:2612.18507v1, Theorem A, specialization exclusions.
-- This is only the arithmetic part of the reflection reduction:
-- the motivic reflection/twist and CM inputs require their own proofs.
def mpvtExcluded (t : ℚ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 1/2 ∨ t = 4 ∨
  t = 1/4 ∨ t = 4/3 ∨ t = 3/4

theorem mpvt_reflection_obstruction (t : ℚ) :
    (mpvtExcluded t ∧ mpvtExcluded (1-t)) ↔
      t = 0 ∨ t = 1 ∨ t = 1/2 ∨ t = 1/4 ∨ t = 3/4 := by
  constructor
  · rintro ⟨ht, hr⟩
    unfold mpvtExcluded at ht hr
    rcases ht with h | h | h | h | h | h | h | h
    all_goals subst t <;> norm_num at hr <;> norm_num
  · intro h
    rcases h with h | h | h | h | h
    all_goals subst t <;> norm_num [mpvtExcluded]

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- The reflection does not remove the half. It must be supplied by
-- the CM argument. No assertion of automorphy is built into this lemma.
theorem reflection_reduction (M : ℚ → Prop)
    (ordinary : ∀ t, ¬mpvtExcluded t → M t)
    (reflect : ∀ t, t ≠ 0 → t ≠ 1 → M (1-t) → M t)
    (half : M (1/2)) (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hq : t ≠ 1/4) (h3 : t ≠ 3/4) : M t := by
  by_cases ht : mpvtExcluded t
  · apply reflect t h0 h1
    by_cases hr : mpvtExcluded (1-t)
    · rcases (mpvt_reflection_obstruction t).mp ⟨ht,hr⟩ with e|e|e|e|e
      · exact (h0 e).elim
      · exact (h1 e).elim
      · rw [e,show (1:ℚ)-1/2 = 1/2 by norm_num]
        exact half
      · exact (hq e).elim
      · exact (h3 e).elim
    · exact ordinary _ hr
  exact ordinary _ ht

theorem quarter_auxiliary_prime (N bound : ℕ) (hn : 0 < N) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ 5 ≤ p ∧ ¬ p ∣ N ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ ≠ p := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (N + bound + 5)
  have h : ¬ p ∣ N := fun d => (by have := Nat.le_of_dvd hn d; omega)
  exact ⟨p,prime,by omega,by omega,h,fun ℓ _ d e => h (e ▸ d)⟩

-- The two upper characters change by inverse primary twists.
theorem primary_pair_reduction {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (a z : Rˣ) (h : z^(p^n) = 1) :
    red ((a*z : Rˣ) : R) = red (a : R) ∧
    red (((a*z)⁻¹ : Rˣ) : R) = red ((a⁻¹ : Rˣ) : R) := by
  have hz : ∀ u : Rˣ, u^(p^n) = 1 → red (u : R) = 1 := by
    intro u hu
    apply primePowerRoot_eq_one p n
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  have hi : (z⁻¹)^(p^n) = 1 := by rw [inv_pow,h,inv_one]
  constructor
  · rw [Units.val_mul,map_mul,hz z h,mul_one]
  · rw [mul_inv_rev,Units.val_mul,map_mul,hz _ hi,one_mul]

end PaperIII.RevisedModularity
namespace PaperIII.RevisedModularity

-- MPVT v1, equation (4): the two choices of auxiliary root at each
-- quarter point are reciprocal and neither is a root of unity.
-- This verifies the nonvanishing required to define k, not its local valuation.
theorem quarter_auxiliary_roots (t : ℝ) (ht : t = 1/4 ∨ t = 3/4) :
    ∃ a b : ℝ, a*b = 1 ∧ a+b = 2-4/t ∧
      ∀ n : ℕ, n ≠ 0 → a^n - 1 ≠ 0 ∧ b^n - 1 ≠ 0 := by
  have finish (a b : ℝ) (hp : a*b = 1) (hs : a+b = 2-4/t)
      (ha : a < -1) :
      ∃ a b : ℝ, a*b = 1 ∧ a+b = 2-4/t ∧
        ∀ n : ℕ, n ≠ 0 → a^n - 1 ≠ 0 ∧ b^n - 1 ≠ 0 := by
    refine ⟨a,b,hp,hs,?_⟩
    have hab : 1 < |a| := by rw [abs_of_neg (by linarith : a < 0)]; linarith
    have hge (j : ℕ) : 1 ≤ |a|^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (sub_nonneg.mpr hab.le)]
    intro n hn
    have hlt : 1 < |a|^n := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ j =>
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hge j)) (sub_nonneg.mpr hab.le)]
    have hna : a^n ≠ 1 := by
      intro eq
      rw [← abs_pow,eq,abs_one] at hlt
      exact (lt_irrefl 1) hlt
    have hnb : b^n ≠ 1 := by
      intro eq
      have h : a^n*b^n = 1 := by rw [← mul_pow,hp,one_pow]
      rw [eq,mul_one] at h
      exact hna h
    exact ⟨sub_ne_zero.mpr hna,sub_ne_zero.mpr hnb⟩
  rcases ht with ht | ht
  · have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    apply finish (-7-4*Real.sqrt 3) (-7+4*Real.sqrt 3)
    · nlinarith [hsq]
    · rw [ht]
      ring
    · nlinarith [Real.sqrt_nonneg 3]
  · apply finish (-3) (-1/3)
    · norm_num
    · rw [ht]
      norm_num
    · norm_num

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity

-- MPVT Remark 4.1: on a good residual fibre, reciprocal roots
-- of the auxiliary polynomial cannot specialize to either sign of one.
theorem auxiliary_residue_roots_ne_sign {k : Type*} [Field k]
    (t a b : k) (h2 : (2:k) ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hp : a*b = 1) (hs : a+b = 2-4/t) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ b ≠ 1 ∧ b ≠ -1 := by
  have h4 : (4:k) ≠ 0 := by
    simpa only [show (2:k)*2 = 4 by ring] using mul_ne_zero h2 h2
  have hsign (x y : k) (hxy : x*y = 1) (hxy' : x+y = 2-4/t) :
      x ≠ 1 ∧ x ≠ -1 := by
    constructor
    · intro hx
      have hy : y = 1 := by simpa [hx] using hxy
      have he : (4:k)/t = 0 := by
        rw [hx,hy] at hxy'
        linear_combination hxy'
      exact (div_ne_zero h4 ht) he
    · intro hx
      have hy : y = -1 := by
        rw [hx] at hxy
        linear_combination -hxy
      have he : (4:k)/t = 4 := by
        rw [hx,hy] at hxy'
        linear_combination hxy'
      have hmul : (4:k) = 4*t := (div_eq_iff ht).mp he
      have hz : (4:k)*(t-1) = 0 := by linear_combination -hmul
      exact ht1 (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h4))
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_mul] at hp
    exact zero_ne_one hp
  have hb : b ≠ 0 := by
    intro h
    rw [h,mul_zero] at hp
    exact zero_ne_one hp
  obtain ⟨ha1,han⟩ := hsign a b hp hs
  obtain ⟨hb1,hbn⟩ := hsign b a (by simpa [mul_comm] using hp)
    (by simpa [add_comm] using hs)
  exact ⟨ha,hb,ha1,han,hb1,hbn⟩

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- MPVT equation (5): for integral reciprocal quarter roots with a real
-- realization and a finite residue map, the actual valuation numerator
-- is nonzero and lies in the kernel of the residue map. Identifying the
-- maps with the chosen number-field prime and its valuation remains open.
theorem quarter_valuation_numerator {R k : Type*} [CommRing R]
    [Field k] [Fintype k] (realMap : R →+* ℝ) (red : R →+* k)
    (a b : R) (t : ℝ) (ht : t = 1/4 ∨ t = 3/4)
    (hp : a*b = 1) (hs : realMap a + realMap b = 2-4/t) :
    a^(Fintype.card k - 1) - 1 ≠ 0 ∧
      red (a^(Fintype.card k - 1) - 1) = 0 := by
  obtain ⟨u,v,huv,hsuv,hpow⟩ := quarter_auxiliary_roots t ht
  have hab : realMap a * realMap b = 1 := by
    rw [← map_mul,hp,map_one]
  have hsum : realMap a + realMap b = u+v := hs.trans hsuv.symm
  have hfactor : (realMap a-u)*(realMap a-v) = 0 := by
    calc
      (realMap a-u)*(realMap a-v) =
          (realMap a)^2 - realMap a*(u+v) + u*v := by ring
      _ = (realMap a)^2 - realMap a*(realMap a+realMap b) + 1 := by
        rw [← hsum,huv]
      _ = 0 := by nlinarith [hab]
  have hcard : 1 < Fintype.card k := Fintype.one_lt_card
  have hn : Fintype.card k - 1 ≠ 0 := by omega
  obtain ⟨hu,hv⟩ := hpow (Fintype.card k - 1) hn
  have hreal : (realMap a)^(Fintype.card k - 1) - 1 ≠ 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · rw [sub_eq_zero.mp h]
      exact hu
    · rw [sub_eq_zero.mp h]
      exact hv
  have hred : red a ≠ 0 := by
    intro h
    have he : red a * red b = 1 := by rw [← map_mul,hp,map_one]
    rw [h,zero_mul] at he
    exact zero_ne_one he
  constructor
  · intro h
    apply hreal
    simpa only [map_sub,map_pow,map_one,map_zero] using congrArg realMap h
  · rw [map_sub,map_pow,map_one,FiniteField.pow_card_sub_one_eq_one _ hred,sub_self]

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- Use the actual normalized additive valuation and canonical residue
-- of a DVR (e.g. localization at a number-field prime). Existence of
-- the reciprocal roots in that localization remains a separate step.
theorem quarter_dvr_valuation {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype (IsLocalRing.ResidueField R)]
    (realMap : R →+* ℝ) (a b : R) (t : ℝ) (ht : t = 1/4 ∨ t = 3/4)
    (hp : a*b = 1) (hs : realMap a + realMap b = 2-4/t) :
    let x := a^(Fintype.card (IsLocalRing.ResidueField R) - 1) - 1
    IsDiscreteValuationRing.addVal R x ≠ 0 ∧
      IsDiscreteValuationRing.addVal R x ≠ ⊤ := by
  obtain ⟨hn,hr⟩ := quarter_valuation_numerator realMap (IsLocalRing.residue R)
    a b t ht hp hs
  dsimp only
  constructor
  · intro hz
    have hu := IsDiscreteValuationRing.addVal_eq_zero_iff.mp hz
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu) hr
  · intro ht'
    exact hn (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht')

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- Construct both quarter-point roots in the actual valuation ring.
-- At 1/4 an integral square root of 3 suffices; at 3/4 only the
-- invertibility of 3 is needed. The chosen prime localization and
-- its residue-field finiteness are separate arithmetic obligations.
theorem quarter_dvr_root_construction {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype (IsLocalRing.ResidueField R)]
    (realMap : R →+* ℝ) (t : ℝ)
    (ht : (t = 1/4 ∧ ∃ s : R, s^2 = 3) ∨ (t = 3/4 ∧ IsUnit (3:R))) :
    ∃ a b : R, a*b = 1 ∧ realMap a + realMap b = 2-4/t ∧
      IsDiscreteValuationRing.addVal R (a^(Fintype.card (IsLocalRing.ResidueField R)-1)-1) ≠ 0 ∧
      IsDiscreteValuationRing.addVal R (a^(Fintype.card (IsLocalRing.ResidueField R)-1)-1) ≠ ⊤ := by
  rcases ht with ⟨ht,⟨s,hsq⟩⟩ | ⟨ht,h3⟩
  · let a : R := -7-4*s
    let b : R := -7+4*s
    have hp : a*b = 1 := by
      dsimp [a,b]
      linear_combination -16*hsq
    have hab : a+b = -14 := by
      dsimp [a,b]
      ring
    have hs : realMap a + realMap b = 2-4/t := by
      have h14 : realMap (14 : R) = 14 := by
        simpa only [Nat.cast_ofNat] using (map_natCast realMap 14)
      rw [← map_add,hab,ht,map_neg,h14]
      norm_num
    exact ⟨a,b,hp,hs,quarter_dvr_valuation realMap a b t (Or.inl ht) hp hs⟩
  · obtain ⟨u,hu⟩ := h3
    let a : R := -(u:R)
    let b : R := -((u⁻¹ : Rˣ):R)
    have hp : a*b = 1 := by simp [a,b]
    have ha : realMap a = -3 := by
      change realMap (-(u : R)) = -3
      rw [hu,map_neg]
      exact congrArg Neg.neg (show realMap (3 : R) = 3 by
        simpa only [Nat.cast_ofNat] using (map_natCast realMap 3))
    have hprod : realMap a * realMap b = 1 := by rw [← map_mul,hp,map_one]
    have hb : realMap b = -(1/3) := by
      rw [ha] at hprod
      linarith
    have hs : realMap a + realMap b = 2-4/t := by
      rw [ha,hb,ht]
      norm_num
    exact ⟨a,b,hp,hs,quarter_dvr_valuation realMap a b t (Or.inr ht) hp hs⟩

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
noncomputable section

-- Lemmas 4.1 and 4.2: prove reflection for the actual integral Euler
-- trace sum, including the omitted x=1 term.  This is the split-prime
-- trace identity, not yet arithmetic motivic descent or automorphy.
theorem actualEulerT_reflection {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (A : MulChar F R) (t : F) (ha : A (-1) = 1) :
    actualEulerT A t = actualEulerT A (1-t) := by
  classical
  let f : F → F := fun x => if x = 1 then 1 else -x/(1-x)
  have hd (x : F) (hx : x ≠ 1) : 1-x ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hx)
  have hden (x : F) (hx : x ≠ 1) :
      1 - (-x/(1-x)) = 1/(1-x) := by
    field_simp [hd x hx] <;> ring
  have hnot (x : F) (hx : x ≠ 1) : -x/(1-x) ≠ 1 := by
    intro h
    have e := hden x hx
    rw [h, sub_self] at e
    exact (div_ne_zero one_ne_zero (hd x hx)) e.symm
  have hi : Function.Involutive f := by
    intro x
    by_cases hx : x = 1
    · subst x
      simp [f]
    · have he : f x = -x/(1-x) := by simp [f,hx]
      rw [he]
      change (if -x/(1-x) = 1 then 1 else -(-x/(1-x))/(1-(-x/(1-x)))) = x
      rw [if_neg (hnot x hx),hden x hx]
      field_simp [hd x hx] <;> ring
  let e : F ≃ F := ⟨f,f,hi,hi⟩
  rw [actualEulerT_eq_neg_S,actualEulerT_eq_neg_S]
  apply congrArg Neg.neg
  unfold actualEulerS
  apply Fintype.sum_equiv e
  intro x
  rw [← actualEuler_integrand, ← actualEuler_integrand]
  change A (x*(1-t*x)/(1-x)) = A (f x*(1-(1-t)*f x)/(1-f x))
  by_cases hx : x = 1
  · subst x
    simp [f, MulChar.map_zero]
  · have he : f x = -x/(1-x) := by simp [f,hx]
    rw [he]
    have hr :
        (-x/(1-x))*(1-(1-t)*(-x/(1-x)))/(1-(-x/(1-x))) =
          -(x*(1-t*x)/(1-x)) := by
      rw [hden x hx]
      field_simp [hd x hx] <;> ring
    rw [hr, ← neg_one_mul, map_mul, ha, one_mul]

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
noncomputable section

/-- Reflection for actual odd-order characters; the sign hypothesis is
derived from the odd exponent rather than assumed. -/
theorem actualEulerT_reflection_odd {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (A : MulChar F R) (N : ℕ) (hN : N % 2 = 1)
    (hA : A ^ N = 1) (t : F) :
    actualEulerT A t = actualEulerT A (1-t) := by
  apply actualEulerT_reflection
  have hs : (A (-1))^2 = 1 := by
    rw [pow_two, ← map_mul]
    simp
  have hp : (A (-1))^N = 1 :=
    actualChar_root_value A N hA (-1) (by simp)
  rw [power_mod_of_root (A (-1)) 2 N hs, hN, pow_one] at hp
  exact hp

/-- Comparison and elementary quadratic descent from the actual Euler
sums on a dense set of conjugacy classes in the normal subgroup.
The arithmetic Frobenius realization, density in the chosen Galois
subgroup, and irreducibility are explicit inputs, not assumed axioms. -/
theorem reflection_twist_of_dense_euler_traces
    {G k : Type*} [Group G] [TopologicalSpace G]
    [Field k] [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (H : Subgroup G) [H.Normal]
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (hQ : ∀ q : G ⧸ H, q * q = 1)
    (S : Set H) (hS : Dense (DenseFrobeniusPromotion.conjugates S))
    (hr : Continuous (r.comp H.subtype)) (hs : Continuous (s.comp H.subtype))
    (h2 : (2:k) ≠ 0) (N : ℕ) (hN : N % 2 = 1)
    {F : H → Type*} [∀ g, Field (F g)] [∀ g, Fintype (F g)]
    (A : ∀ g, MulChar (F g) k) (t : ∀ g, F g)
    (hA : ∀ g ∈ S, A g ^ N = 1)
    (htr : ∀ g ∈ S, (r g.val).trace = actualEulerT (A g) (t g))
    (hts : ∀ g ∈ S, (s g.val).trace = actualEulerT (A g) (1-t g)) :
    ∃ (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)) (η : (G ⧸ H) →* kˣ),
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        (η (QuotientGroup.mk' H g) : k) • e (FinalOddness.matrixRep s g v) := by
  -- The comparison theorem searches for matrixRep of the restricted
  -- matrix homomorphisms, not comp of the upstairs representations.
  -- Register instances at precisely those heads, transporting by definitional equality.
  letI : Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (r.comp H.subtype)) := by
    change Representation.IsSemisimpleRepresentation
      ((FinalOddness.matrixRep r).comp H.subtype)
    apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    letI := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (FinalOddness.matrixRep r)).mp inferInstance
    exact RevisedElementaryDescent.actual_normal_restriction_of_semisimple H
      (FinalOddness.matrixRep r)
  letI : Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (s.comp H.subtype)) := by
    change Representation.IsSemisimpleRepresentation
      ((FinalOddness.matrixRep s).comp H.subtype)
    apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    letI := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (FinalOddness.matrixRep s)).mp inferInstance
    exact RevisedElementaryDescent.actual_normal_restriction_of_semisimple H
      (FinalOddness.matrixRep s)
  have htrace : ∀ g ∈ S, ((s.comp H.subtype) g).trace = ((r.comp H.subtype) g).trace := by
    intro g hg
    change (s g.val).trace = (r g.val).trace
    rw [hts g hg, htr g hg]
    exact (actualEulerT_reflection_odd (A g) N hN (hA g hg) (t g)).symm
  obtain ⟨a⟩ := ArithmeticContinuityAndTwists.dense_frobenius_comparison
    (s.comp H.subtype) (r.comp H.subtype) S hS h2 hs hr htrace
  exact RevisedElementaryDescent.actual_twist_from_restricted_equivalence H
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) hQ a

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters
noncomputable section

-- The actual unshifted Euler curve, on its branch-free field-valued
-- points. This does not assert a cohomological or automorphic comparison.
def reflectionPair {K : Type*} [Field K] (m : ℕ) (p : K × K) : K × K :=
  (-p.1 / (1-p.1), (-1)^m * p.2 / (1-p.1)^2)

theorem reflectionPair_mem {K : Type*} [Field K] (N m : ℕ)
    (hm : m ≤ N) (hN : N % 2 = 1) (t u : K) (hu : u = 1-t)
    (p : PointData N m t) :
    (reflectionPair m p.val).2^N = (radicand N m u).eval (reflectionPair m p.val).1 ∧
    (ArchiveEulerScheme.branchProduct u).eval (reflectionPair m p.val).1 ≠ 0 := by
  subst u
  let x := p.val.1
  let y := p.val.2
  have hy : y^N = x^m * (1-x)^(N-m) * (1-t*x)^m := by
    simpa only [radicand, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C] using p.property.1
  have hb : x * (1-x) * (1-t*x) ≠ 0 := by
    simpa only [ArchiveEulerScheme.branchProduct, eval_mul, eval_sub, eval_one, eval_X, eval_C] using p.property.2
  have hx : x ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).1
  have hd : 1-x ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2
  have hw : 1-t*x ≠ 0 := (mul_ne_zero_iff.mp hb).2
  have h1 : 1-(-x/(1-x)) = 1/(1-x) := by field_simp [hd] <;> ring
  have h2 : 1-(1-t)*(-x/(1-x)) = (1-t*x)/(1-x) := by
    field_simp [hd] <;> ring
  have hn : (-1:K)^N = -1 := by
    have h : N = 2*(N/2)+1 := by omega
    conv_lhs => rw [h, pow_succ, pow_mul]
    norm_num
  have hs : ((-1:K)^m)^N = (-1)^m := by
    calc
      _ = ((-1:K)^N)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m N]
      _ = _ := by rw [hn]
  have hpow : ((1-x)^2)^N = (1-x)^(N+N) := by
    rw [← pow_mul, show 2*N = N+N by omega]
  have hden : (1-x)^(N+N) = (1-x)^(N+m) * (1-x)^(N-m) := by
    rw [← pow_add, show N+m+(N-m) = N+N by omega]
  change (((-1:K)^m*y)/(1-x)^2)^N =
    (radicand N m (1-t)).eval (-x/(1-x)) ∧
    (ArchiveEulerScheme.branchProduct (1-t)).eval (-x/(1-x)) ≠ 0
  constructor
  · simp only [radicand, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
    rw [h1,h2]
    have htgt : (-x/(1-x))^m * (1/(1-x))^(N-m) * ((1-t*x)/(1-x))^m =
        ((-1:K)^m*x^m*(1-t*x)^m)/(1-x)^(N+m) := by
      rw [show -x = (-1:K)*x by ring, div_pow, div_pow, div_pow, mul_pow,
        one_pow, div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add,
        show m+(N-m)+m = N+m by omega]
      ring
    rw [htgt,div_pow,mul_pow,hs,hpow,hy,hden]
    apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd))
      (pow_ne_zero _ hd)).2
    ring
  · simp only [ArchiveEulerScheme.branchProduct, eval_mul, eval_sub, eval_one, eval_X, eval_C]
    rw [h1,h2]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hx) hd)
      (div_ne_zero one_ne_zero hd)) (div_ne_zero hw hd)

-- Involutivity on the actual branch-free points, with no choice of roots.
def eulerReflectionPointEquiv {K : Type*} [Field K] (N m : ℕ)
    (hm : m ≤ N) (hN : N % 2 = 1) (t : K) :
    PointData N m t ≃ PointData N m (1-t) where
  toFun p := ⟨reflectionPair m p.val, reflectionPair_mem N m hm hN t (1-t) rfl p⟩
  invFun p := ⟨reflectionPair m p.val, reflectionPair_mem N m hm hN (1-t) t
    (by ring) p⟩
  left_inv p := by
    apply Subtype.ext
    have hb : p.val.1 * (1-p.val.1) * (1-t*p.val.1) ≠ 0 := by
      simpa only [ArchiveEulerScheme.branchProduct, eval_mul, eval_sub, eval_one, eval_X, eval_C] using p.property.2
    have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2
    have h1 : 1-(-p.val.1/(1-p.val.1)) = 1/(1-p.val.1) := by
      field_simp [hd] <;> ring
    have hs : (-1:K)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
    apply Prod.ext
    · change -(-p.val.1/(1-p.val.1))/(1-(-p.val.1/(1-p.val.1))) = p.val.1
      rw [h1]
      field_simp [hd] <;> ring
    · change (-1:K)^m*((-1)^m*p.val.2/(1-p.val.1)^2)/
          (1-(-p.val.1/(1-p.val.1)))^2 = p.val.2
      rw [h1, ← mul_div_assoc, ← mul_assoc, hs, one_mul]
      field_simp [hd] <;> ring
  right_inv p := by
    apply Subtype.ext
    have hb : p.val.1 * (1-p.val.1) * (1-(1-t)*p.val.1) ≠ 0 := by
      simpa only [ArchiveEulerScheme.branchProduct, eval_mul, eval_sub, eval_one, eval_X, eval_C] using p.property.2
    have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2
    have h1 : 1-(-p.val.1/(1-p.val.1)) = 1/(1-p.val.1) := by
      field_simp [hd] <;> ring
    have hs : (-1:K)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
    apply Prod.ext
    · change -(-p.val.1/(1-p.val.1))/(1-(-p.val.1/(1-p.val.1))) = p.val.1
      rw [h1]
      field_simp [hd] <;> ring
    · change (-1:K)^m*((-1)^m*p.val.2/(1-p.val.1)^2)/
          (1-(-p.val.1/(1-p.val.1)))^2 = p.val.2
      rw [h1, ← mul_div_assoc, ← mul_assoc, hs, one_mul]
      field_simp [hd] <;> ring

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The reflection identities over any commutative ring, using an
explicit inverse of the branch factor. This is valid in the actual
localized coordinate ring, not just on field-valued points. -/
theorem reflection_localized_coordinates {R : Type*} [CommRing R]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1)
    (t x y d : R) (hd : (1-x)*d = 1)
    (hy : y^N = x^m*(1-x)^(N-m)*(1-t*x)^m)
    (hb : IsUnit (x*(1-x)*(1-t*x))) :
    let x' := -x*d
    let y' := (-1)^m*y*d^2
    y'^N = x'^m*(1-x')^(N-m)*(1-(1-t)*x')^m ∧
      IsUnit (x'*(1-x')*(1-(1-t)*x')) := by
  dsimp only
  have h1 : 1-(-x*d) = d := by linear_combination -hd
  have h2 : 1-(1-t)*(-x*d) = (1-t*x)*d := by
    linear_combination -hd
  have hn : (-1:R)^N = -1 := by
    have h : N = 2*(N/2)+1 := by omega
    conv_lhs => rw [h, pow_succ, pow_mul]
    norm_num
  have hs : ((-1:R)^m)^N = (-1)^m := by
    calc
      _ = ((-1:R)^N)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m N]
      _ = _ := by rw [hn]
  have hsplit : d^(N+N) = d^m*d^(N-m)*d^m*d^(N-m) := by
    rw [← pow_add, ← pow_add, ← pow_add, show m+(N-m)+m+(N-m) = N+N by omega]
  have hcancel : (1-x)^(N-m)*d^(N-m) = 1 := by rw [← mul_pow, hd, one_pow]
  constructor
  · rw [h1,h2]
    calc
      ((-1:R)^m*y*d^2)^N =
          (-1:R)^m*(x^m*(1-x)^(N-m)*(1-t*x)^m)*d^(N+N) := by
        rw [mul_pow, mul_pow, hs, hy, ← pow_mul, show 2*N = N+N by omega]
      _ = (-1:R)^m*x^m*d^m*d^(N-m)*(1-t*x)^m*d^m*
          ((1-x)^(N-m)*d^(N-m)) := by rw [hsplit]; ring
      _ = (-x*d)^m*d^(N-m)*((1-t*x)*d)^m := by
        rw [hcancel,mul_one,show -x = (-1:R)*x by ring, mul_pow, mul_pow, mul_pow]
        ring
  · rw [h1,h2]
    have ud : IsUnit d := ⟨⟨d,1-x,by rw [mul_comm,hd],hd⟩,rfl⟩
    have hp : (-x*d)*d*((1-t*x)*d) =
        -(x*(1-x)*(1-t*x)*d^4) := by
      calc
        _ = -(x*(1-t*x)*d^3) := by ring
        _ = -(x*(1-t*x)*d^3*((1-x)*d)) := by rw [hd,mul_one]
        _ = _ := by ring
    rw [hp]
    exact (hb.mul (ud.pow 4)).neg

/-- State the three coordinate identities in a single abstract
commutative ring, so elaboration does not search through the concrete
AdjoinRoot/localization scalar towers for homogeneous multiplication. -/
def ReflectionCoordinateIdentities {R : Type*} [CommRing R]
    (m : ℕ) (x y d u v : R) : Prop :=
  (1-x)*d = 1 ∧ u = -x*d ∧ v = (-1)^m*y*d^2

private theorem reflection_lift_point {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (N m : ℕ) (t : K) (x y : A)
    (he : y^N = (aeval x) (radicand N m t))
    (hunit : IsUnit ((aeval x) (ArchiveEulerScheme.branchProduct t))) :
    ∃ g : openRootRing N m t →ₐ[K] A,
      g (xCoordinate N m t) = x ∧ g (yCoordinate N m t) = y := by
  let f : RootRing N m t →ₐ[K] A :=
    AdjoinRoot.liftAlgHom (eulerPolynomial N m t) (aeval x) y (by
      change Polynomial.eval₂ (aeval x).toRingHom y (X^N-C (radicand N m t)) = 0
      rw [Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C]
      change y^N - (aeval x) (radicand N m t) = 0
      exact sub_eq_zero.mpr he)
  have hf (p : K[X]) : f (AdjoinRoot.of (eulerPolynomial N m t) p) = (aeval x) p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hfu : IsUnit (f (denominator N m t)) := by
    change IsUnit (f (AdjoinRoot.of (eulerPolynomial N m t) (ArchiveEulerScheme.branchProduct t)))
    rw [hf]
    exact hunit
  let g : openRootRing N m t →ₐ[K] A :=
    IsLocalization.Away.liftAlgHom (denominator N m t) (f := f) hfu
  have hg (a : RootRing N m t) :
      g (algebraMap (RootRing N m t) (openRootRing N m t) a) = f a := by
    dsimp only [g]
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  refine ⟨g,?_,?_⟩
  · rw [xCoordinate,hg,hf,aeval_X] <;> rfl
  · rw [yCoordinate,hg]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem reflection_evals {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (N m : ℕ) (t : K) (x : A) :
    (aeval x) (radicand N m t) = x^m*(1-x)^(N-m)*(1-algebraMap K A t*x)^m ∧
    (aeval x) (ArchiveEulerScheme.branchProduct t) = x*(1-x)*(1-algebraMap K A t*x) := by
  constructor <;> simp only [radicand,ArchiveEulerScheme.branchProduct,map_mul,map_pow,map_sub,
    map_one,aeval_X,aeval_C]

private theorem reflection_to_algebra {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K) (x y : A)
    (hy0 : y^N = (aeval x) (radicand N m t))
    (hb0 : IsUnit ((aeval x) (ArchiveEulerScheme.branchProduct t))) :
    ∃ (d : A) (g : openRootRing N m (1-t) →ₐ[K] A),
      ReflectionCoordinateIdentities m x y d
        (g (xCoordinate N m (1-t))) (g (yCoordinate N m (1-t))) := by
  have hy : y^N = x^m*(1-x)^(N-m)*(1-algebraMap K A t*x)^m := by
    simpa only [radicand,map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C] using hy0
  have hb : IsUnit (x*(1-x)*(1-algebraMap K A t*x)) := by
    simpa only [ArchiveEulerScheme.branchProduct,map_mul,map_sub,map_one,aeval_X,aeval_C] using hb0
  obtain ⟨u,hu⟩ := hb
  let d : A := x*(1-algebraMap K A t*x)*((u⁻¹ : Aˣ) : A)
  have hd : (1-x)*d = 1 := by
    calc
      _ = (x*(1-x)*(1-algebraMap K A t*x))*((u⁻¹ : Aˣ) : A) := by
        dsimp only [d]
        ring
      _ = 1 := by rw [← hu]; simp
  let x' : A := -x*d
  let y' : A := (-1)^m*y*d^2
  obtain ⟨he,hunit⟩ := reflection_localized_coordinates N m hm hN
    (algebraMap K A t) x y d hd hy ⟨u,hu⟩
  change y'^N = x'^m*(1-x')^(N-m)*(1-(1-algebraMap K A t)*x')^m at he
  change IsUnit (x'*(1-x')*(1-(1-algebraMap K A t)*x')) at hunit
  obtain ⟨hr,hb'⟩ := reflection_evals N m (1-t) x'
  rw [map_sub,map_one] at hr hb'
  obtain ⟨g,hxg,hyg⟩ := reflection_lift_point N m (1-t) x' y' (he.trans hr.symm)
    (by rw [hb']; exact hunit)
  exact ⟨d,g,hd,hxg,hyg⟩

/-- Construct the actual reflection homomorphism of localized Euler
coordinate rings by the universal properties of AdjoinRoot and Away.
The inverse and deck/cohomology compatibility are separate targets. -/
theorem actualEulerReflectionRingHom {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K) :
    ∃ (d : openRootRing N m t)
      (f : openRootRing N m (1-t) →ₐ[K] openRootRing N m t),
      ReflectionCoordinateIdentities (R := openRootRing N m t) m
        (xCoordinate N m t) (yCoordinate N m t) d
        (f (xCoordinate N m (1-t))) (f (yCoordinate N m (1-t))) := by
  let A := openRootRing N m t
  let x : A := xCoordinate N m t
  let y : A := yCoordinate N m t
  let P : K[X] →ₐ[K] A := IsScalarTower.toAlgHom K K[X] A
  have hP : P = aeval x := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  have hy0 := congrArg (algebraMap (RootRing N m t) A) (root_equation N m t)
  rw [map_pow] at hy0
  change y^N = P (radicand N m t) at hy0
  rw [hP] at hy0
  have hb0 := IsLocalization.Away.algebraMap_isUnit (S := A) (denominator N m t)
  change IsUnit (P (ArchiveEulerScheme.branchProduct t)) at hb0
  rw [hP] at hb0
  exact reflection_to_algebra N m hm hN t x y hy0 hb0

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- The inverse identities on the two coordinate generators.
theorem reflection_composite_coordinates {R S : Type*} [CommRing R] [CommRing S]
    (m : ℕ) (x y d : R) (u v e : S)
    (f : S →+* R) (g : R →+* S)
    (hf : ReflectionCoordinateIdentities m x y d (f u) (f v))
    (hg : ReflectionCoordinateIdentities m u v e (g x) (g y)) :
    f (g x) = x ∧ f (g y) = y := by
  rcases hf with ⟨hd,hfu,hfv⟩
  rcases hg with ⟨he,hgu,hgv⟩
  have h1 : 1-f u = d := by
    rw [hfu]
    linear_combination -hd
  have he' : d * f e = 1 := by
    have hh := congrArg f he
    simp only [map_mul,map_sub,map_one] at hh
    rwa [h1] at hh
  have heq : f e = 1-x := by
    calc
      f e = ((1-x)*d)*f e := by rw [hd,one_mul]
      _ = (1-x)*(d*f e) := by ring
      _ = 1-x := by rw [he',mul_one]
  have hs : (-1:R)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
  constructor
  · simp only [hgu,map_neg,map_mul,hfu,heq]
    calc
      _ = x*((1-x)*d) := by ring
      _ = x := by rw [hd,mul_one]
  · simp only [hgv,map_mul,map_pow,map_neg,map_one,hfv,heq]
    calc
      _ = ((-1:R)^m*(-1)^m)*y*((1-x)*d)^2 := by ring
      _ = y := by rw [hs,hd,one_pow,one_mul,mul_one]

-- The Away/AdjoinRoot extensionality chain already used for field
-- points in EulerOpenPointRealization applies to every target algebra.
theorem actualEulerOpenAlgHom_ext {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (N m : ℕ) (t : K) (f g : openRootRing N m t →ₐ[K] A)
    (hx : f (xCoordinate N m t) = g (xCoordinate N m t))
    (hy : f (yCoordinate N m t) = g (yCoordinate N m t)) : f = g := by
  let P : K[X] →ₐ[K] openRootRing N m t := IsScalarTower.toAlgHom K K[X] _
  have hp : f.comp P = g.comp P := by
    apply Polynomial.algHom_ext
    exact hx
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m t))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    exact AlgHom.congr_fun hp p
  · exact hy

/-- Isomorphism of the actual localized Euler coordinate rings. -/
theorem actualEulerReflectionAlgEquiv {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K) :
    Nonempty (openRootRing N m t ≃ₐ[K] openRootRing N m (1-t)) := by
  obtain ⟨d,f,hf⟩ := actualEulerReflectionRingHom N m hm hN t
  have back := actualEulerReflectionRingHom N m hm hN (1-t)
  rw [show 1-(1-t) = t by ring] at back
  obtain ⟨e,g,hg⟩ := back
  have hfg := reflection_composite_coordinates m
    (xCoordinate N m t) (yCoordinate N m t) d
    (xCoordinate N m (1-t)) (yCoordinate N m (1-t)) e
    f.toRingHom g.toRingHom hf hg
  have hgf := reflection_composite_coordinates m
    (xCoordinate N m (1-t)) (yCoordinate N m (1-t)) e
    (xCoordinate N m t) (yCoordinate N m t) d
    g.toRingHom f.toRingHom hg hf
  have hleft : f.comp g = AlgHom.id K (openRootRing N m t) :=
    actualEulerOpenAlgHom_ext N m t _ _ hfg.1 hfg.2
  have hright : g.comp f = AlgHom.id K (openRootRing N m (1-t)) :=
    actualEulerOpenAlgHom_ext N m (1-t) _ _ hgf.1 hgf.2
  exact ⟨AlgEquiv.ofAlgHom g f hright hleft⟩

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- The actual deck map fixes the base field, so it is an algebra map.
private def reflectionDeckAlg {K : Type*} [Field K]
    (N m : ℕ) (t : K) (z : rootsOfUnity N K) :
    openRootRing N m t →ₐ[K] openRootRing N m t where
  toRingHom := openDeck N m t z
  commutes' k := by
    change openDeck N m t z
      (algebraMap (RootRing N m t) (openRootRing N m t)
        (AdjoinRoot.of (eulerPolynomial N m t) (C k))) = _
    rw [openDeck_base, rootDeck_of] <;> rfl

private theorem reflectionDeck_x {K : Type*} [Field K]
    (N m : ℕ) (t : K) (z : rootsOfUnity N K) :
    reflectionDeckAlg N m t z (xCoordinate N m t) = xCoordinate N m t := by
  change openDeck N m t z (xCoordinate N m t) = _
  rw [xCoordinate, openDeck_base, rootDeck_of]

private theorem reflectionDeck_y {K : Type*} [Field K]
    (N m : ℕ) (t : K) (z : rootsOfUnity N K) :
    reflectionDeckAlg N m t z (yCoordinate N m t) =
      (algebraMap K (openRootRing N m t) ((z : Kˣ) : K)) *
        yCoordinate N m t := by
  change openDeck N m t z (yCoordinate N m t) = _
  rw [yCoordinate, openDeck_base, rootDeck_root, map_mul]
  rfl

-- If the deck transformations fix x and scale y by the same scalar,
-- the reflection commutes on the two generators, including the
-- inverse of 1-x.  Work over generic algebras to control elaboration.
private theorem reflection_deck_coordinates
    {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (m : ℕ) (x y d : A) (u v : B) (c : K)
    (f : B →ₐ[K] A) (D : A →ₐ[K] A) (E : B →ₐ[K] B)
    (hf : ReflectionCoordinateIdentities m x y d (f u) (f v))
    (hDx : D x = x) (hDy : D y = algebraMap K A c * y)
    (hEu : E u = u) (hEv : E v = algebraMap K B c * v) :
    D (f u) = f (E u) ∧ D (f v) = f (E v) := by
  rcases hf with ⟨hd,hfu,hfv⟩
  have hD : (1-x)*D d = 1 := by
    have hh := congrArg D hd
    simpa only [map_mul,map_sub,map_one,hDx] using hh
  have hdD : D d = d := by
    calc
      D d = ((1-x)*d)*D d := by rw [hd,one_mul]
      _ = d*((1-x)*D d) := by ring
      _ = d := by rw [hD,mul_one]
  constructor
  · simp only [hfu,hEu,map_mul,map_neg,hDx,hdD]
  · simp only [hfv,hEv,map_mul,map_pow,map_neg,map_one,hDy,hdD,AlgHom.commutes]
    ring

/-- Actual inverse reflection homomorphisms, with the forward map
intertwining the actual roots-of-unity deck actions. -/
theorem actualEulerReflectionDeckEquivariant {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K) :
    ∃ (f : openRootRing N m (1-t) →ₐ[K] openRootRing N m t)
      (g : openRootRing N m t →ₐ[K] openRootRing N m (1-t)),
      f.comp g = AlgHom.id K (openRootRing N m t) ∧
      g.comp f = AlgHom.id K (openRootRing N m (1-t)) ∧
      ∀ z : rootsOfUnity N K,
        (openDeck N m t z).comp f.toRingHom =
          f.toRingHom.comp (openDeck N m (1-t) z) := by
  obtain ⟨d,f,hf⟩ := actualEulerReflectionRingHom N m hm hN t
  have back := actualEulerReflectionRingHom N m hm hN (1-t)
  rw [show 1-(1-t) = t by ring] at back
  obtain ⟨e,g,hg⟩ := back
  have hfg := reflection_composite_coordinates m
    (xCoordinate N m t) (yCoordinate N m t) d
    (xCoordinate N m (1-t)) (yCoordinate N m (1-t)) e
    f.toRingHom g.toRingHom hf hg
  have hgf := reflection_composite_coordinates m
    (xCoordinate N m (1-t)) (yCoordinate N m (1-t)) e
    (xCoordinate N m t) (yCoordinate N m t) d
    g.toRingHom f.toRingHom hg hf
  refine ⟨f,g,actualEulerOpenAlgHom_ext N m t _ _ hfg.1 hfg.2,
    actualEulerOpenAlgHom_ext N m (1-t) _ _ hgf.1 hgf.2,?_⟩
  intro z
  let D := reflectionDeckAlg N m t z
  let E := reflectionDeckAlg N m (1-t) z
  have h := reflection_deck_coordinates m
    (xCoordinate N m t) (yCoordinate N m t) d
    (xCoordinate N m (1-t)) (yCoordinate N m (1-t)) ((z : Kˣ) : K)
    f D E hf (reflectionDeck_x N m t z) (reflectionDeck_y N m t z)
    (reflectionDeck_x N m (1-t) z) (reflectionDeck_y N m (1-t) z)
  have hh : D.comp f = f.comp E :=
    actualEulerOpenAlgHom_ext N m (1-t) _ _ h.1 h.2
  exact congrArg AlgHom.toRingHom hh

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The actual reflection isomorphism of affine schemes intertwines
the actual deck maps, by contravariance of Spec. -/
theorem actualEulerReflectionSchemeIso {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K) :
    ∃ e : branchFreeScheme N m t ≅ branchFreeScheme N m (1-t),
      ∀ z : rootsOfUnity N K,
        openDeckMap N m t z ≫ e.hom = e.hom ≫ openDeckMap N m (1-t) z := by
  obtain ⟨f,g,hfg,hgf,hdeck⟩ := actualEulerReflectionDeckEquivariant N m hm hN t
  have hfg' : f.toRingHom.comp g.toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hfg
  have hgf' : g.toRingHom.comp f.toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hgf
  let e : branchFreeScheme N m t ≅ branchFreeScheme N m (1-t) :=
    { hom := Spec.map (CommRingCat.ofHom f.toRingHom)
      inv := Spec.map (CommRingCat.ofHom g.toRingHom)
      hom_inv_id := by
        change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          Spec.map (CommRingCat.ofHom g.toRingHom) = 𝟙 _
        rw [← Spec.map_comp]
        change Spec.map (CommRingCat.ofHom (f.toRingHom.comp g.toRingHom)) = 𝟙 _
        rw [hfg']
        exact Spec.map_id _
      inv_hom_id := by
        change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) = 𝟙 _
        rw [← Spec.map_comp]
        change Spec.map (CommRingCat.ofHom (g.toRingHom.comp f.toRingHom)) = 𝟙 _
        rw [hgf']
        exact Spec.map_id _ }
  refine ⟨e, ?_⟩
  intro z
  change Spec.map (CommRingCat.ofHom (openDeck N m t z)) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) =
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (openDeck N m (1-t) z))
  rw [← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((openDeck N m t z).comp f.toRingHom)) =
    Spec.map (CommRingCat.ofHom (f.toRingHom.comp (openDeck N m (1-t) z)))
  rw [hdeck z]

/-- Reflection transports the actual integral pro-étale cohomology,
intertwining pullback by each deck automorphism. This concerns open
schemes, not yet the descended smooth proper primitive motive. -/
theorem actualEulerReflectionIntegralH1 {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K)
    (ell : ℕ) [Fact ell.Prime] :
    ∃ F : (branchFreeScheme N m (1-t)).EllAdicCohomology ell 1 ≃ₗ[ℤ_[ell]]
        (branchFreeScheme N m t).EllAdicCohomology ell 1,
      ∀ (z : rootsOfUnity N K) (v : (branchFreeScheme N m (1-t)).EllAdicCohomology ell 1),
        F (Scheme.ellAdicCohomologyEquiv
          (openDeckAut N m (1-t) z).unop.asIso ell 1 v) =
        Scheme.ellAdicCohomologyEquiv
          (openDeckAut N m t z).unop.asIso ell 1 (F v) := by
  obtain ⟨e,he⟩ := actualEulerReflectionSchemeIso N m hm hN t
  refine ⟨Scheme.ellAdicCohomologyLinearEquiv e ell 1, ?_⟩
  intro z v
  let d := (openDeckAut N m t z).unop.asIso
  let d' := (openDeckAut N m (1-t) z).unop.asIso
  have h : d ≪≫ e = e ≪≫ d' := by
    apply Iso.ext
    exact he z
  change Scheme.ellAdicCohomologyEquiv e ell 1
      (Scheme.ellAdicCohomologyEquiv d' ell 1 v) =
    Scheme.ellAdicCohomologyEquiv d ell 1
      (Scheme.ellAdicCohomologyEquiv e ell 1 v)
  calc
    _ = Scheme.ellAdicCohomologyEquiv (e ≪≫ d') ell 1 v :=
      (Scheme.ellAdicCohomologyEquiv_trans ell e d' 1 v).symm
    _ = Scheme.ellAdicCohomologyEquiv (d ≪≫ e) ell 1 v := by rw [h]
    _ = _ := Scheme.ellAdicCohomologyEquiv_trans ell d e 1 v

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- Extend an actual intertwining equivalence over a coefficient algebra.
private theorem reflection_baseChange_intertwines
    {R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (F : V ≃ₗ[R] W) (A : V →ₗ[R] V) (B : W →ₗ[R] W)
    (h : ∀ v, F (A v) = B (F v)) (v : S ⊗[R] V) :
    (F.baseChange R S V W) (A.baseChange S v) =
      B.baseChange S ((F.baseChange R S V W) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a v =>
      change a ⊗ₜ[R] F (A v) = a ⊗ₜ[R] B (F v)
      rw [h v]
  | add v w hv hw =>
      simp only [map_add, hv, hw]

/-- Transport the actual coefficient-extended open Euler cohomology
and its character projector range, using the verified integral
reflection. No smooth proper or arithmetic descent comparison is
asserted here. -/
theorem actualEulerReflectionCharacterSpace {K : Type*} [Field K]
    (N m : ℕ) (hm : m ≤ N) (hN : N % 2 = 1) (t : K)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N K)] :
    ∃ F : (L ⊗[ℚ_[ell]] (branchFreeScheme N m (1-t)).RationalEllAdicCohomology ell 1)
        ≃ₗ[L] (L ⊗[ℚ_[ell]] (branchFreeScheme N m t).RationalEllAdicCohomology ell 1),
      (∀ z v, F (deckCoefficientH1 N m (1-t) ell L z v) =
        deckCoefficientH1 N m t ell L z (F v)) ∧
      ∀ (χ : rootsOfUnity N K →* Lˣ) v,
        v ∈ characterSpace N m (1-t) ell L χ ↔
          F v ∈ characterSpace N m t ell L χ := by
  obtain ⟨F₀,h₀⟩ := actualEulerReflectionIntegralH1 N m hm hN t ell
  let F₁ := F₀.baseChange ℤ_[ell] ℚ_[ell] _ _
  let F₂ := F₁.baseChange ℚ_[ell] L _ _
  have h₁ (z : rootsOfUnity N K)
      (v : (branchFreeScheme N m (1-t)).RationalEllAdicCohomology ell 1) :
      F₁ (deckRationalH1 N m (1-t) ell z v) =
        deckRationalH1 N m t ell z (F₁ v) := by
    let A := (branchFreeScheme N m (1-t)).ellAdicCohomologyAutRepresentation ell 1
      (openDeckAut N m (1-t) z)
    let B := (branchFreeScheme N m t).ellAdicCohomologyAutRepresentation ell 1
      (openDeckAut N m t z)
    have h (w : (branchFreeScheme N m (1-t)).EllAdicCohomology ell 1) :
        F₀ (A w) = B (F₀ w) := h₀ z w
    exact reflection_baseChange_intertwines (S := ℚ_[ell]) F₀ A B h v
  have h₂ (z : rootsOfUnity N K)
      (v : L ⊗[ℚ_[ell]] (branchFreeScheme N m (1-t)).RationalEllAdicCohomology ell 1) :
      F₂ (deckCoefficientH1 N m (1-t) ell L z v) =
        deckCoefficientH1 N m t ell L z (F₂ v) :=
    reflection_baseChange_intertwines (S := L) F₁
      (deckRationalH1 N m (1-t) ell z) (deckRationalH1 N m t ell z) (h₁ z) v
  refine ⟨F₂,h₂,?_⟩
  have hp : 0 < Fintype.card (rootsOfUnity N K) := Fintype.card_pos
  have hc : (Fintype.card (rootsOfUnity N K) : L) ≠ 0 := by
    have hbase : (Fintype.card (rootsOfUnity N K) : ℚ_[ell]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    intro hzero
    apply hbase
    apply (algebraMap ℚ_[ell] L).injective
    rw [map_natCast,map_zero]
    exact hzero
  intro χ v
  rw [mem_characterSpace N m (1-t) ell L χ hc,
      mem_characterSpace N m t ell L χ hc]
  constructor
  · intro h z
    rw [← h₂ z v, h z, map_smul]
  · intro h z
    apply F₂.injective
    rw [h₂ z v, h z, map_smul]

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- Work in the polynomial Euler chart Y^N = x^m (1-x)^(N-m) (1-t*x)^m.
-- In normalized coordinates y=Y/(1-x), the involution is
-- (x,y) ↦ ((t*x)⁻¹,y⁻¹). The next calculation constructs it in rings.
private theorem inversion_localized_coordinates {R : Type*} [CommRing R]
    (N m : ℕ) (hm : m ≤ N) (t x y d e : R)
    (hd : (t*x)*d = 1) (he : y*e = 1)
    (hy : y^N = x^m*(1-x)^(N-m)*(1-t*x)^m)
    (ub : IsUnit (1-x)) (uc : IsUnit (1-t*x)) (ut : IsUnit t) :
    (((1-d)*(1-x))*e)^N = d^m*(1-d)^(N-m)*(1-t*d)^m ∧
      IsUnit (d*(1-d)*(1-t*d)) := by
  have hA : d*(1-t*x) = -(1-d) := by linear_combination -hd
  have hB : x*(1-t*d) = -(1-x) := by linear_combination -hd
  have hC : 1-t*d = -((1-x)*t*d) := by linear_combination -hd
  have hpair : d*(1-t*d)*x*(1-t*x) = (1-d)*(1-x) := by
    calc
      _ = (d*(1-t*x))*(x*(1-t*d)) := by ring
      _ = (-(1-d))*(-(1-x)) := by rw [hA,hB]
      _ = _ := by ring
  have hprod : (d^m*(1-d)^(N-m)*(1-t*d)^m)*y^N =
      ((1-d)*(1-x))^N := by
    rw [hy]
    calc
      _ = (d*(1-t*d)*x*(1-t*x))^m*((1-d)*(1-x))^(N-m) := by
        simp only [mul_pow]
        ring
      _ = _ := by rw [hpair, ← pow_add, Nat.add_sub_of_le hm]
  have hprod' : (((1-d)*(1-x))*e)^N*y^N = ((1-d)*(1-x))^N := by
    rw [← mul_pow, show ((1-d)*(1-x)*e)*y = (1-d)*(1-x) by
      calc
        _ = (1-d)*(1-x)*(y*e) := by ring
        _ = _ := by rw [he,mul_one]]
  have heN : y^N*e^N = 1 := by rw [← mul_pow,he,one_pow]
  constructor
  · calc
      _ = ((((1-d)*(1-x))*e)^N*y^N)*e^N := by simp only [mul_assoc,heN,mul_one]
      _ = ((d^m*(1-d)^(N-m)*(1-t*d)^m)*y^N)*e^N := by rw [hprod',hprod]
      _ = _ := by simp only [mul_assoc,heN,mul_one]
  · have ud : IsUnit d := ⟨⟨d,t*x,by rw [mul_comm,hd],hd⟩,rfl⟩
    have u1 : IsUnit (1-d) := by
      have h : 1-d = -(d*(1-t*x)) := by rw [hA,neg_neg]
      rw [h]
      exact (ud.mul uc).neg
    have u2 : IsUnit (1-t*d) := by
      rw [hC]
      exact ((ub.mul ut).mul ud).neg
    exact (ud.mul u1).mul u2


-- Keep the polynomial-ring calculation generic so elaboration does not
-- repeatedly unfold the iterated AdjoinRoot/Away ring instances.
def InversionCoordinateIdentities {R : Type*} [CommRing R]
    (T x y d e u v : R) : Prop :=
  (T*x)*d = 1 ∧ y*e = 1 ∧ u = d ∧ v = ((1-d)*(1-x))*e

private theorem inversion_to_algebra {K A : Type*} [Field K]
    [CommRing A] [Algebra K A] (N m : ℕ) (hN : 0 < N)
    (hm : m ≤ N) (t : K) (ht : t ≠ 0) (x y : A)
    (hy0 : y^N = (aeval x) (radicand N m t))
    (hb0 : IsUnit ((aeval x) (ArchiveEulerScheme.branchProduct t))) :
    ∃ (d e : A) (f : openRootRing N m t →ₐ[K] A),
      InversionCoordinateIdentities (algebraMap K A t) x y d e
        (f (xCoordinate N m t)) (f (yCoordinate N m t)) := by
  let T : A := algebraMap K A t
  obtain ⟨hr,hb'⟩ := reflection_evals N m t x
  have hy : y^N = x^m*(1-x)^(N-m)*(1-T*x)^m := hy0.trans hr
  have hb : IsUnit (x*(1-x)*(1-T*x)) := by rw [← hb']; exact hb0
  obtain ⟨u,hu⟩ := hb
  let w : A := ((u⁻¹ : Aˣ) : A)
  have hw : x*(1-x)*(1-T*x)*w = 1 := by rw [← hu]; simp [w]
  have hxw : x*((1-x)*(1-T*x)*w) = 1 := by
    calc
      _ = x*(1-x)*(1-T*x)*w := by ring
      _ = 1 := hw
  have hbw : (1-x)*(x*(1-T*x)*w) = 1 := by
    calc
      _ = x*(1-x)*(1-T*x)*w := by ring
      _ = 1 := hw
  have hcw : (1-T*x)*(x*(1-x)*w) = 1 := by
    calc
      _ = x*(1-x)*(1-T*x)*w := by ring
      _ = 1 := hw
  have ux : IsUnit x := ⟨⟨x,(1-x)*(1-T*x)*w,hxw,by rw [mul_comm,hxw]⟩,rfl⟩
  have ub : IsUnit (1-x) := ⟨⟨1-x,x*(1-T*x)*w,hbw,by rw [mul_comm,hbw]⟩,rfl⟩
  have uc : IsUnit (1-T*x) := ⟨⟨1-T*x,x*(1-x)*w,hcw,by rw [mul_comm,hcw]⟩,rfl⟩
  have ut : IsUnit T := (isUnit_iff_ne_zero.mpr ht).map (algebraMap K A)
  obtain ⟨v,hv⟩ := ut.mul ux
  let d : A := ((v⁻¹ : Aˣ) : A)
  have hd : (T*x)*d = 1 := by rw [← hv]; simp [d]
  have uyN : IsUnit (y^N) := by rw [hy]; exact ((ux.pow m).mul (ub.pow (N-m))).mul (uc.pow m)
  obtain ⟨z,hz⟩ := uyN
  let e : A := y^(N-1)*((z⁻¹ : Aˣ) : A)
  have he : y*e = 1 := by
    calc
      _ = y^N*((z⁻¹ : Aˣ) : A) := by
        dsimp only [e]
        rw [← mul_assoc, ← pow_succ', show N-1+1=N by omega]
      _ = 1 := by rw [← hz]; simp
  obtain ⟨hE,hU⟩ := inversion_localized_coordinates N m hm T x y d e hd he hy ub uc ut
  obtain ⟨hR,hB⟩ := reflection_evals N m t d
  obtain ⟨f,hfx,hfy⟩ := reflection_lift_point N m t d (((1-d)*(1-x))*e)
    (hE.trans hR.symm) (by rw [hB]; exact hU)
  exact ⟨d,e,f,hd,he,hfx,hfy⟩

/-- Construct the actual inversion morphism on the localized polynomial
Euler coordinate ring, not just a permutation of geometric points.
Its square, deck conjugation and proper extension remain separate gates. -/
theorem actualEulerInversionRingHom {K : Type*} [Field K]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : K) (ht : t ≠ 0) :
    ∃ (d e : openRootRing N m t)
      (f : openRootRing N m t →ₐ[K] openRootRing N m t),
      InversionCoordinateIdentities (R := openRootRing N m t)
        (algebraMap K (openRootRing N m t) t)
        (xCoordinate N m t) (yCoordinate N m t) d e
        (f (xCoordinate N m t)) (f (yCoordinate N m t)) := by
  let A := openRootRing N m t
  let x : A := xCoordinate N m t
  let y : A := yCoordinate N m t
  let P : K[X] →ₐ[K] A := IsScalarTower.toAlgHom K K[X] A
  have hP : P = aeval x := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  have hy0 := congrArg (algebraMap (RootRing N m t) A) (root_equation N m t)
  rw [map_pow] at hy0
  change y^N = P (radicand N m t) at hy0
  rw [hP] at hy0
  have hb0 := IsLocalization.Away.algebraMap_isUnit (S := A) (denominator N m t)
  change IsUnit (P (ArchiveEulerScheme.branchProduct t)) at hb0
  rw [hP] at hb0
  exact inversion_to_algebra N m hN hm t ht x y hy0 hb0

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem inversion_square_coordinates
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (t : K) (x y d e : A) (f : A →ₐ[K] A)
    (hf : InversionCoordinateIdentities (algebraMap K A t) x y d e
      (f x) (f y)) : f (f x) = x ∧ f (f y) = y := by
  rcases hf with ⟨hd,he,hx,hy⟩
  have hfd : (algebraMap K A t * d) * f d = 1 := by
    have hh := congrArg f hd
    simpa only [map_mul, map_one, AlgHom.commutes, hx] using hh
  have hdx : f d = x := by
    calc
      f d = ((algebraMap K A t * x)*d)*f d := by rw [hd,one_mul]
      _ = x*((algebraMap K A t*d)*f d) := by ring
      _ = x := by rw [hfd,mul_one]
  have hfe : (((1-d)*(1-x))*e)*f e = 1 := by
    have hh := congrArg f he
    simpa only [map_mul, map_one, hy] using hh
  constructor
  · rw [hx,hdx]
  · calc
      f (f y) = ((1-x)*(1-d))*f e := by
        rw [hy,map_mul,map_mul,map_sub,map_sub,map_one,hdx,hx]
      _ = y*((((1-d)*(1-x))*e)*f e) := by
        calc
          _ = ((1-x)*(1-d))*f e*(y*e) := by rw [he,mul_one]
          _ = _ := by ring
      _ = y := by rw [hfe,mul_one]

/-- The actual localized Euler inversion is an involution on its coordinate
ring. This is an identity of algebra maps, before taking cohomology. -/
theorem actualEulerInversionInvolutive {K : Type*} [Field K]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : K) (ht : t ≠ 0) :
    ∃ (d e : openRootRing N m t)
      (f : openRootRing N m t →ₐ[K] openRootRing N m t),
      InversionCoordinateIdentities (R := openRootRing N m t)
        (algebraMap K (openRootRing N m t) t)
        (xCoordinate N m t) (yCoordinate N m t) d e
        (f (xCoordinate N m t)) (f (yCoordinate N m t)) ∧
      f.comp f = AlgHom.id K (openRootRing N m t) := by
  obtain ⟨d,e,f,hf⟩ := actualEulerInversionRingHom N m hN hm t ht
  have h := inversion_square_coordinates t
    (xCoordinate N m t) (yCoordinate N m t) d e f hf
  exact ⟨d,e,f,hf,actualEulerOpenAlgHom_ext N m t _ _ h.1 h.2⟩

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem inversion_deck_coordinates
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (t c c' : K) (x y d e : A) (f D E : A →ₐ[K] A)
    (hf : InversionCoordinateIdentities (algebraMap K A t) x y d e (f x) (f y))
    (hcc : c * c' = 1)
    (hDx : D x = x) (hDy : D y = algebraMap K A c * y)
    (hEx : E x = x) (hEy : E y = algebraMap K A c' * y) :
    D (f x) = f (E x) ∧ D (f y) = f (E y) := by
  rcases hf with ⟨hd,he,hx,hy⟩
  have hD : (algebraMap K A t * x)*D d = 1 := by
    have hh := congrArg D hd
    simpa only [map_mul,map_one,AlgHom.commutes,hDx] using hh
  have hdD : D d = d := by
    calc
      D d = ((algebraMap K A t*x)*d)*D d := by rw [hd,one_mul]
      _ = d*((algebraMap K A t*x)*D d) := by ring
      _ = d := by rw [hD,mul_one]
  have hccA : algebraMap K A c * algebraMap K A c' = 1 := by
    rw [← map_mul,hcc,map_one]
  have hDe : (algebraMap K A c*y)*D e = 1 := by
    have hh := congrArg D he
    simpa only [map_mul,map_one,hDy] using hh
  have heD : D e = algebraMap K A c' * e := by
    calc
      D e = (algebraMap K A c*algebraMap K A c')*(y*e)*D e := by
        rw [hccA,he,one_mul,one_mul]
      _ = (algebraMap K A c'*e)*((algebraMap K A c*y)*D e) := by ring
      _ = algebraMap K A c'*e := by rw [hDe,mul_one]
  constructor
  · rw [hx,hdD,hEx,hx]
  · rw [hy,map_mul,map_mul,map_sub,map_sub,map_one,hdD,hDx,heD,
        hEy,map_mul,AlgHom.commutes,hy]
    ring

/-- The actual Euler inversion, already proved involutive, reverses
the actual deck action on the localized coordinate ring. -/
theorem actualEulerInversionDeckAntiequivariant {K : Type*} [Field K]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : K) (ht : t ≠ 0) :
    ∃ (d e : openRootRing N m t)
      (f : openRootRing N m t →ₐ[K] openRootRing N m t),
      InversionCoordinateIdentities (R := openRootRing N m t)
        (algebraMap K (openRootRing N m t) t)
        (xCoordinate N m t) (yCoordinate N m t) d e
        (f (xCoordinate N m t)) (f (yCoordinate N m t)) ∧
      f.comp f = AlgHom.id K (openRootRing N m t) ∧
      ∀ z : rootsOfUnity N K,
        (openDeck N m t z).comp f.toRingHom =
          f.toRingHom.comp (openDeck N m t z⁻¹) := by
  obtain ⟨d,e,f,hf,hsq⟩ := actualEulerInversionInvolutive N m hN hm t ht
  refine ⟨d,e,f,hf,hsq,?_⟩
  intro z
  let D := reflectionDeckAlg N m t z
  let E := reflectionDeckAlg N m t z⁻¹
  have hcc : (((z : Kˣ) : K) * (((z⁻¹ : rootsOfUnity N K) : Kˣ) : K)) = 1 := by
    change ((z : Kˣ) : K) * (((z : Kˣ)⁻¹ : Kˣ) : K) = 1
    simp
  have h := inversion_deck_coordinates t ((z : Kˣ) : K)
    (((z⁻¹ : rootsOfUnity N K) : Kˣ) : K)
    (xCoordinate N m t) (yCoordinate N m t) d e f D E hf hcc
    (reflectionDeck_x N m t z) (reflectionDeck_y N m t z)
    (reflectionDeck_x N m t z⁻¹) (reflectionDeck_y N m t z⁻¹)
  have hh : D.comp f = f.comp E := actualEulerOpenAlgHom_ext N m t _ _ h.1 h.2
  exact congrArg AlgHom.toRingHom hh

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
open EulerArithmeticFrobeniusRoot EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem inversion_commutes_coordinates {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] (C : A →+* A) (T x y d e : A) (f : A →ₐ[K] A)
    (hf : InversionCoordinateIdentities T x y d e (f x) (f y))
    (hT : C T = T) (hx : C x = x) (hy : C y = y) :
    C (f x) = f (C x) ∧ C (f y) = f (C y) := by
  obtain ⟨hd,he,hfx,hfy⟩ := hf
  have inv_fixed (b c : A) (hbc : b*c = 1) (hb : C b = b) : C c = c := by
    have hh := congrArg C hbc
    rw [map_mul,hb,map_one] at hh
    calc
      C c = C c * (b*c) := by rw [hbc,mul_one]
      _ = (b*C c)*c := by ring
      _ = c := by rw [hh,one_mul]
  have hd' := inv_fixed _ _ hd (by rw [map_mul,hT,hx])
  have he' := inv_fixed _ _ he hy
  constructor
  · rw [hx,hfx,hd']
  · rw [hy,hfy,map_mul,map_mul,map_sub,map_sub,map_one,hd',hx,he']

/-- The actual Euler inversion over an extended coefficient field commutes
with every coefficient automorphism fixing the parameter's base field.
The same involution also reverses the actual deck action. -/
theorem actualEulerInversionGaloisEquivariant
    (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : F) (ht : t ≠ 0) :
    ∃ f : openRootRing N m (algebraMap F Ω t) →ₐ[Ω]
        openRootRing N m (algebraMap F Ω t),
      f.comp f = AlgHom.id Ω _ ∧
      (∀ z : rootsOfUnity N Ω,
        (openDeck N m (algebraMap F Ω t) z).comp f.toRingHom =
          f.toRingHom.comp (openDeck N m (algebraMap F Ω t) z⁻¹)) ∧
      ∀ σ : Ω ≃ₐ[F] Ω,
        (openCoefficientMap F Ω N m t σ).comp f.toRingHom =
          f.toRingHom.comp (openCoefficientMap F Ω N m t σ) := by
  let s := algebraMap F Ω t
  let A := openRootRing N m s
  let x : A := xCoordinate N m s
  let y : A := yCoordinate N m s
  obtain ⟨d,e,f,hf,hs,hdeck⟩ :=
    actualEulerInversionDeckAntiequivariant N m hN hm s
      (fun h => ht ((algebraMap F Ω).injective (h.trans (map_zero (algebraMap F Ω)).symm)))
  refine ⟨f,hs,hdeck,?_⟩
  intro σ
  let Cσ : A →+* A := openCoefficientMap F Ω N m t σ
  have hCx : Cσ x = x := by
    change openCoefficientMap F Ω N m t σ (xCoordinate N m s) = _
    rw [xCoordinate,openCoefficient_base,rootCoefficient_of,Polynomial.map_X]
    rfl
  have hCy : Cσ y = y := by
    change openCoefficientMap F Ω N m t σ (yCoordinate N m s) = _
    rw [yCoordinate,openCoefficient_base,rootCoefficient_root]
    rfl
  have hCk (k : Ω) : Cσ (algebraMap Ω A k) = algebraMap Ω A (σ k) := by
    change openCoefficientMap F Ω N m t σ
      (algebraMap (RootRing N m s) A (AdjoinRoot.of (eulerPolynomial N m s) (Polynomial.C k))) = _
    rw [openCoefficient_base,rootCoefficient_of,Polynomial.map_C]
    rfl
  have hCs : Cσ (algebraMap Ω A s) = algebraMap Ω A s := by
    rw [hCk]
    congr 1
    exact σ.commutes t
  obtain ⟨hX,hY⟩ := inversion_commutes_coordinates Cσ (algebraMap Ω A s) x y d e f hf hCs hCx hCy
  let P : Polynomial Ω →+* A :=
    (algebraMap (RootRing N m s) A).comp (AdjoinRoot.of (eulerPolynomial N m s))
  let l := (Cσ.comp f.toRingHom).comp P
  let r := (f.toRingHom.comp Cσ).comp P
  have hconst (k : Ω) : l (Polynomial.C k) = r (Polynomial.C k) := by
    change Cσ (f (algebraMap Ω A k)) = f (Cσ (algebraMap Ω A k))
    rw [AlgHom.commutes,hCk,AlgHom.commutes]
  have hvar : l X = r X := hX
  have hp : l = r := Polynomial.ringHom_ext (f := l) (g := r) hconst hvar
  change Cσ.comp f.toRingHom = f.toRingHom.comp Cσ
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m s))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    exact RingHom.congr_fun hp p
  · exact hY

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open Polynomial EulerOpenPointRealization Manuscript16Parameters ActualEulerGeneralDeck
open EulerArithmeticFrobeniusRoot EulerOpenFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Retain the coordinate identities of the existing Galois-equivariant
inversion witness. This makes its agreement with the geometric point
action provable, rather than comparing two unrelated existential maps. -/
theorem actualEulerInversionGaloisEquivariant_with_coordinates
    (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : F) (ht : t ≠ 0) :
    ∃ (d e : openRootRing N m (algebraMap F Ω t))
      (f : openRootRing N m (algebraMap F Ω t) →ₐ[Ω]
        openRootRing N m (algebraMap F Ω t)),
      InversionCoordinateIdentities
        (algebraMap Ω (openRootRing N m (algebraMap F Ω t)) (algebraMap F Ω t))
        (xCoordinate N m (algebraMap F Ω t)) (yCoordinate N m (algebraMap F Ω t))
        d e (f (xCoordinate N m (algebraMap F Ω t)))
        (f (yCoordinate N m (algebraMap F Ω t))) ∧
      f.comp f = AlgHom.id Ω _ ∧
      (∀ z : rootsOfUnity N Ω,
        (openDeck N m (algebraMap F Ω t) z).comp f.toRingHom =
          f.toRingHom.comp (openDeck N m (algebraMap F Ω t) z⁻¹)) ∧
      ∀ σ : Ω ≃ₐ[F] Ω,
        (openCoefficientMap F Ω N m t σ).comp f.toRingHom =
          f.toRingHom.comp (openCoefficientMap F Ω N m t σ) := by
  let s := algebraMap F Ω t
  let A := openRootRing N m s
  let x : A := xCoordinate N m s
  let y : A := yCoordinate N m s
  obtain ⟨d,e,f,hf,hs,hdeck⟩ :=
    actualEulerInversionDeckAntiequivariant N m hN hm s
      (fun h => ht ((algebraMap F Ω).injective (h.trans (map_zero (algebraMap F Ω)).symm)))
  refine ⟨d,e,f,hf,hs,hdeck,?_⟩
  intro σ
  let Cσ : A →+* A := openCoefficientMap F Ω N m t σ
  have hCx : Cσ x = x := by
    change openCoefficientMap F Ω N m t σ (xCoordinate N m s) = _
    rw [xCoordinate,openCoefficient_base,rootCoefficient_of,Polynomial.map_X]
    rfl
  have hCy : Cσ y = y := by
    change openCoefficientMap F Ω N m t σ (yCoordinate N m s) = _
    rw [yCoordinate,openCoefficient_base,rootCoefficient_root]
    rfl
  have hCk (k : Ω) : Cσ (algebraMap Ω A k) = algebraMap Ω A (σ k) := by
    change openCoefficientMap F Ω N m t σ
      (algebraMap (RootRing N m s) A (AdjoinRoot.of (eulerPolynomial N m s) (Polynomial.C k))) = _
    rw [openCoefficient_base,rootCoefficient_of,Polynomial.map_C]
    rfl
  have hCs : Cσ (algebraMap Ω A s) = algebraMap Ω A s := by
    rw [hCk]
    congr 1
    exact σ.commutes t
  obtain ⟨hX,hY⟩ := inversion_commutes_coordinates Cσ (algebraMap Ω A s) x y d e f hf hCs hCx hCy
  let P : Polynomial Ω →+* A :=
    (algebraMap (RootRing N m s) A).comp (AdjoinRoot.of (eulerPolynomial N m s))
  let l := (Cσ.comp f.toRingHom).comp P
  let r := (f.toRingHom.comp Cσ).comp P
  have hconst (k : Ω) : l (Polynomial.C k) = r (Polynomial.C k) := by
    change Cσ (f (algebraMap Ω A k)) = f (Cσ (algebraMap Ω A k))
    rw [AlgHom.commutes,hCk,AlgHom.commutes]
  have hvar : l X = r X := hX
  have hp : l = r := Polynomial.ringHom_ext (f := l) (g := r) hconst hvar
  change Cσ.comp f.toRingHom = f.toRingHom.comp Cσ
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m s))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    exact RingHom.congr_fun hp p
  · exact hY

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

/-- The auxiliary prime in MPVT v1, proof of Theorem A, Case I, can
be chosen simultaneously congruent to one modulo every original
denominator prime and the terminal prime 3. Arbitrary lower bounds
permit exclusion of all finitely many bad rational primes. The
cyclotomic local-field and motive comparisons are separate. -/
theorem quarter_auxiliary_split_prime (N bound : ℕ) (hn : 0 < N) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ 5 < p ∧ ¬ p ∣ N ∧
      p ≡ 1 [MOD (3*N)] ∧
      (∀ q : ℕ, q ∣ N → p ≡ 1 [MOD q]) ∧ p ≡ 1 [MOD 3] := by
  have hmod : 3*N ≠ 0 := by positivity
  obtain ⟨p,hp,hgt,hcong⟩ :=
    Nat.exists_prime_gt_modEq_one (k := 3*N) (N+bound+5) hmod
  have hnd : ¬ p ∣ N := by
    intro hd
    have he := Nat.le_of_dvd hn hd
    omega
  have hNdiv : N ∣ 3*N := ⟨3, by ring⟩
  have h3div : 3 ∣ 3*N := ⟨N, rfl⟩
  refine ⟨p,hp,by omega,by omega,hnd,hcong,?_,Nat.ModEq.of_dvd h3div hcong⟩
  intro q hq
  exact Nat.ModEq.of_dvd (dvd_trans hq hNdiv) hcong

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField

/-- At the auxiliary primes chosen for the quarter-point chain, the
prime-to-p cyclotomic field has actual residue degree and ramification
index one at every prime over p. Use Mathlib's cyclotomic ideal
theorems, not merely the congruence on rational integers.
The completion identification and the mixed p-power real subfield
are subsequent obligations. -/
theorem quarter_auxiliary_cyclotomic_split
    (N bound : ℕ) [NeZero N] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ 5 < p ∧ ¬ p ∣ N ∧
      p ≡ 1 [MOD (3*N)] ∧
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime]
        [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))],
        P.inertiaDeg ℤ = 1 ∧ P.ramificationIdx ℤ = 1 := by
  obtain ⟨p,hp,hb,h5,hnd,hcong,hdiv,h3⟩ :=
    quarter_auxiliary_split_prime N bound (Nat.pos_of_ne_zero (NeZero.ne N))
  letI : Fact p.Prime := ⟨hp⟩
  have hcast : (p : ZMod N) = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff p 1 N).2 (hdiv N (dvd_refl N))
  refine ⟨p,hp,hb,h5,hnd,hcong,?_⟩
  intro P hP hOver
  constructor
  · rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hnd, hcast]
    exact orderOf_one
  · exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hnd

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField

/-- Ramification and inertia in the full mixed auxiliary cyclotomic
field, at every prime over the chosen rational prime p. This retains
arbitrary positive p-power depth (written k+1), as required by MPVT
Theorem 4.3. It does not yet identify the real intermediate completion
or its quadratic character. -/
theorem quarter_auxiliary_mixed_cyclotomic_ramification
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    P.inertiaDeg ℤ = 1 ∧ P.ramificationIdx ℤ = p^k*(p-1) := by
  have hcast : (p : ZMod N) = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff p 1 N).2 hcong
  constructor
  · rw [IsCyclotomicExtension.Rat.inertiaDeg_eq
      (p^(k+1)*N) (m := N) (p := p) (k := k) K P rfl hnd, hcast]
    exact orderOf_one
  · exact IsCyclotomicExtension.Rat.ramificationIdx_eq
      (p^(k+1)*N) (m := N) (p := p) (k := k) K P rfl hnd

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField

/-- Complete splitting descends to the actual prime-to-p cyclotomic
subfield, in particular the real original field. The primes are
related by contraction, and the indices are those of rings of integers. -/
theorem quarter_auxiliary_prime_to_p_subfield_split
    (N p : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N])
    (M K : Type*) [Field M] [NumberField M] [Field K] [NumberField K]
    [Algebra M K] [IsCyclotomicExtension {N} ℚ K]
    (P : Ideal (𝓞 M)) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver P] [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    P.inertiaDeg ℤ = 1 ∧ P.ramificationIdx ℤ = 1 := by
  letI : NeZero N := ⟨fun h => hnd (h.symm ▸ dvd_zero p)⟩
  have hcast : (p : ZMod N) = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff p 1 N).2 hcong
  have hf : Q.inertiaDeg ℤ = 1 := by
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K Q hnd, hcast]
    exact orderOf_one
  have he : Q.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K Q hnd
  constructor
  · apply Nat.dvd_one.mp
    rw [← hf]
    exact Ideal.inertiaDeg_below_dvd (R := ℤ) P Q
  · apply Nat.dvd_one.mp
    rw [← he]
    exact Ideal.ramificationIdx_below_dvd (R := ℤ) P Q

/-- Relative ramification in the full auxiliary cyclotomic field over
the original prime-to-p subfield, with actual contracted prime ideals.
This uses the absolute ramification calculation and multiplicativity,
not an assumed relative local degree. The real auxiliary intermediate
completion is still a separate step. -/
theorem quarter_auxiliary_mixed_over_split_subfield
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N])
    (M K L : Type*) [Field M] [NumberField M] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra M K] [Algebra M L]
    [IsCyclotomicExtension {N} ℚ K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ L]
    (P : Ideal (𝓞 M)) (Q : Ideal (𝓞 K)) (S : Ideal (𝓞 L))
    [Q.IsPrime] [S.IsPrime] [Q.LiesOver P] [S.LiesOver P]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [S.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    S.inertiaDeg (𝓞 M) = 1 ∧ S.ramificationIdx (𝓞 M) = p^k*(p-1) := by
  obtain ⟨hf, he⟩ :=
    quarter_auxiliary_prime_to_p_subfield_split N p hnd hcong M K P Q
  obtain ⟨hf', he'⟩ :=
    quarter_auxiliary_mixed_cyclotomic_ramification N p k hnd hcong L S
  have hft := Ideal.inertiaDeg_tower (R := ℤ) P S
  have het := Ideal.ramificationIdx_tower (R := ℤ) P S
  rw [hf, one_mul] at hft
  rw [he, one_mul] at het
  exact ⟨hft.symm.trans hf', het.symm.trans he'⟩

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField

/-- At a split auxiliary prime, adjoining the prime-to-p cyclotomic
part to the full p-power cyclotomic field introduces neither additional
ramification nor residue extension at the chosen contracted primes.
This is the actual ideal-theoretic comparison; it does not assert an
identification of real auxiliary completions. -/
theorem quarter_auxiliary_mixed_over_prime_power
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N])
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsCyclotomicExtension {p^(k+1)} ℚ F]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ L]
    (Q : Ideal (𝓞 F)) (S : Ideal (𝓞 L)) [Q.IsPrime] [S.IsPrime]
    [S.LiesOver Q]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [S.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] :
    S.inertiaDeg (𝓞 F) = 1 ∧ S.ramificationIdx (𝓞 F) = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  letI : IsCyclotomicExtension {p^(k+1)*1} ℚ F := by simpa using
    (inferInstance : IsCyclotomicExtension {p^(k+1)} ℚ F)
  obtain ⟨hf, he⟩ :=
    quarter_auxiliary_mixed_cyclotomic_ramification 1 p k hp1
      (by simp only [Nat.ModEq, Nat.mod_one]) F Q
  obtain ⟨hf', he'⟩ :=
    quarter_auxiliary_mixed_cyclotomic_ramification N p k hnd hcong L S
  have hft := Ideal.inertiaDeg_tower (R := ℤ) Q S
  have het := Ideal.ramificationIdx_tower (R := ℤ) Q S
  rw [hf, one_mul] at hft
  rw [he, he'] at het
  have hpos : 0 < p^k*(p-1) :=
    Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)
  refine ⟨hft.symm.trans hf', ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  simpa only [mul_one] using het.symm

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open ManuscriptFields
noncomputable section

/-- CRT constructs the actual partial conjugation of the mixed
cyclotomic field. It inverts the prime-power roots and fixes the
prime-to-p roots. Thus it is nontrivial on the pure auxiliary
cyclotomic factor, while fixing its real generators. The inertia
group membership at a specified prime is a separate obligation. -/
theorem quarter_auxiliary_partial_conjugation (r N : ℕ)
    [NeZero r] [NeZero N] [NeZero (r*N)]
    (hr : 2 < r) (hc : r.Coprime N) :
    ∃ σ : full (r*N) ≃ₐ[ℚ] full (r*N),
      (∀ x : full (r*N), x^N = 1 → σ x = x) ∧
      (∀ x : full (r*N), x^r = 1 → σ x = x⁻¹) ∧
      ∀ x : full (r*N), x^r = 1 → σ (x+x⁻¹) = x+x⁻¹ := by
  let a := (Nat.chineseRemainder hc (r-1) 1).val
  have haR : a ≡ r-1 [MOD r] :=
    (Nat.chineseRemainder hc (r-1) 1).property.1
  have haN : a ≡ 1 [MOD N] :=
    (Nat.chineseRemainder hc (r-1) 1).property.2
  have hcast : ((r-1 : ℕ) : ZMod r) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    simp
  have ha : (a : ZMod r) = -1 :=
    ((ZMod.natCast_eq_natCast_iff a (r-1) r).2 haR).trans hcast
  have hR : a*a ≡ 1 [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff (a*a) 1 r).1
    simp only [Nat.cast_mul, Nat.cast_one, ha, neg_mul_neg, one_mul]
  have hN : a*a ≡ 1 [MOD N] := by simpa only [mul_one] using haN.mul haN
  have hcop : a.Coprime (r*N) :=
    Nat.coprime_of_mul_modEq_one a ((Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hR,hN⟩)
  let z := root (r*N)
  have hz : IsPrimitiveRoot z (r*N) := root_primitive (r*N)
  have hw : IsPrimitiveRoot (z^a) (r*N) := hz.pow_of_coprime a hcop
  let σ := rootEquiv (r*N) (z^a) hw
  have hmin : minpoly ℚ (hz.powerBasis ℚ).gen = minpoly ℚ (hw.powerBasis ℚ).gen := by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (r*N)))).symm.trans
      (hw.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (r*N))))
  have hσz : σ z = z^a := by
    simpa only [σ,z,rootEquiv,IsPrimitiveRoot.powerBasis_gen] using
      PowerBasis.equivOfMinpoly_gen (hz.powerBasis ℚ) (hw.powerBasis ℚ) hmin
  have hσ (x : full (r*N)) (hx : x^(r*N) = 1) : σ x = x^a := by
    obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one hx
    rw [← hj,map_pow,hσz,← pow_mul,← pow_mul,mul_comm a j]
  have reducePow (x : full (r*N)) (d b : ℕ) (hx : x^d = 1) :
      x^b = x^(b%d) := by
    calc
      x^b = x^(b%d+d*(b/d)) := by rw [Nat.mod_add_div]
      _ = x^(b%d) := by rw [pow_add,pow_mul,hx,one_pow,mul_one]
  have samePow (x : full (r*N)) (d b c : ℕ) (hx : x^d = 1)
      (h : b ≡ c [MOD d]) : x^b = x^c := by
    rw [reducePow x d b hx,reducePow x d c hx]
    exact congrArg (fun j : ℕ => x^j) h
  have fixN (x : full (r*N)) (hx : x^N = 1) : σ x = x := by
    have hx' : x^(r*N) = 1 := by
      calc
        x^(r*N) = x^(N*r) := congrArg (fun n : ℕ => x^n) (Nat.mul_comm r N)
        _ = (x^N)^r := pow_mul x N r
        _ = 1 := by rw [hx, one_pow]
    rw [hσ x hx',samePow x N a 1 hx haN,pow_one]
  have invR (x : full (r*N)) (hx : x^r = 1) : σ x = x⁻¹ := by
    have hx' : x^(r*N) = 1 := by rw [pow_mul,hx,one_pow]
    rw [hσ x hx',samePow x r a (r-1) hx haR]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show r-1+1 = r by omega,hx]
  refine ⟨σ,fixN,invR,?_⟩
  intro x hx
  rw [map_add,map_inv₀,invR x hx,inv_inv,add_comm]

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- The CRT partial conjugation acts trivially on the actual residue
ring at every prime of characteristic p. Instead of choosing Bezout
exponents, compare the p^k powers of the integral generator and
cancel by injectivity of the iterated Frobenius. The conclusion is
the elementwise inertia condition, not an assumed local character. -/
theorem quarter_auxiliary_partial_conjugation_inertia
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    [CharP (RingOfIntegers (full (p^k*N)) ⧸ P) p] :
    ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
      (∀ x : full (p^k*N), x^N = 1 → σ x = x) ∧
      (∀ x : full (p^k*N), x^(p^k) = 1 → σ x = x⁻¹) ∧
      (∀ x : full (p^k*N), x^(p^k) = 1 →
        σ (x+x⁻¹) = x+x⁻¹) ∧
      ∀ a : RingOfIntegers (full (p^k*N)),
        RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P := by
  obtain ⟨σ, hfix, hinv, hreal⟩ :=
    quarter_auxiliary_partial_conjugation (p^k) N hr hc
  refine ⟨σ, hfix, hinv, hreal, ?_⟩
  let K := full (p^k*N)
  let S := RingOfIntegers K
  let z₀ := root (p^k*N)
  have hz : IsPrimitiveRoot z₀ (p^k*N) := root_primitive _
  let z : S := hz.toInteger
  let f : S →+* S := RingOfIntegers.mapRingHom σ.toRingHom
  let q : S →+* (S ⧸ P) := Ideal.Quotient.mk P
  have hN : (z₀^(p^k))^N = 1 := by
    rw [← pow_mul]
    exact hz.pow_eq_one
  have hfixpow : f (z^(p^k)) = z^(p^k) := by
    apply RingOfIntegers.coe_injective
    change σ (algebraMap S K (z^(p^k))) =
      algebraMap S K (z^(p^k))
    rw [map_pow]
    change σ ((↑z : K)^(p^k)) = (↑z : K)^(p^k)
    have hzcoe : (↑z : K) = z₀ := hz.coe_toInteger
    rw [hzcoe]
    exact hfix _ hN
  have hqpow : (q (f z))^(p^k) = (q z)^(p^k) := by
    simpa only [map_pow] using congrArg q hfixpow
  have hqz : q (f z) = q z := by
    apply iterateFrobenius_inj (S ⧸ P) p k
    simpa only [iterateFrobenius_def] using hqpow
  let b := hz.integralPowerBasis
  have hb : b.gen = z := hz.integralPowerBasis_gen
  have heq : (q.comp f).toIntAlgHom = q.toIntAlgHom := by
    apply b.algHom_ext
    change q (f b.gen) = q b.gen
    rw [hb]
    exact hqz
  intro a
  have ha : q (f a) = q a :=
    congrArg (fun g : S →ₐ[ℤ] (S ⧸ P) => g a) heq
  change f a - a ∈ P
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change q (f a - a) = 0
  rw [map_sub, ha, sub_self]

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- At an actual prime containing p, partial conjugation belongs to
the elementwise inertia subgroup and acts nontrivially on the
primitive prime-power factor. No characteristic assumption on the
residue ring is supplied: it follows from primality and containment.
This is the finite cyclotomic witness, not yet the local character
comparison on the absolute Galois group. -/
theorem quarter_auxiliary_nontrivial_inertia_at_prime
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
      (∀ x : full (p^k*N), x^N = 1 → σ x = x) ∧
      (∀ x : full (p^k*N), x^(p^k) = 1 → σ x = x⁻¹) ∧
      (∀ x : full (p^k*N), x^(p^k) = 1 →
        σ (x+x⁻¹) = x+x⁻¹) ∧
      (∀ a : RingOfIntegers (full (p^k*N)),
        RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P) ∧
      σ (root (p^k*N)^N) ≠ root (p^k*N)^N := by
  let S := RingOfIntegers (full (p^k*N))
  have hpzero : (p : S ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  letI : CharP (S ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero (R := S ⧸ P) (Fact.out : p.Prime)).2 hpzero
  obtain ⟨σ,hfix,hinv,hreal,hI⟩ :=
    quarter_auxiliary_partial_conjugation_inertia p k N hr hc P
  refine ⟨σ,hfix,hinv,hreal,hI,?_⟩
  let z := root (p^k*N)
  have hz : IsPrimitiveRoot z (p^k*N) := root_primitive _
  let y := z^N
  have hy : y^(p^k) = 1 := by
    calc
      y^(p^k) = z^(N*p^k) := (pow_mul z N (p^k)).symm
      _ = z^(p^k*N) := congrArg (fun n : ℕ => z^n) (Nat.mul_comm N (p^k))
      _ = 1 := hz.pow_eq_one
  have hy0 : y ≠ 0 := by
    intro he
    rw [he,zero_pow (NeZero.ne (p^k))] at hy
    exact zero_ne_one hy
  change σ y ≠ y
  intro he
  have hin : y = y⁻¹ := he.symm.trans (hinv y hy)
  have h2 : y^2 = 1 := by
    calc
      y^2 = y*y := pow_two y
      _ = y*y⁻¹ := congrArg (fun a => y*a) hin
      _ = 1 := mul_inv_cancel₀ hy0
  have hd : p^k*N ∣ N*2 := hz.dvd_of_pow_eq_one (N*2) (by
    rw [pow_mul]
    exact h2)
  have hlt : N*2 < p^k*N := by
    calc
      N*2 = 2*N := Nat.mul_comm N 2
      _ < p^k*N := Nat.mul_lt_mul_of_pos_right hr (NeZero.pos N)
  exact (Nat.not_le_of_lt hlt)
    (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) (by decide)) hd)

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- The finite inertia witness fixes the entire mixed real auxiliary
compositum, realized in the same algebraic closure as the original
cyclotomic fields. This is the field-level bridge needed for the
integral-lower-parameter case of MPVT Remark 4.4(a); it does not
assert the comparison of absolute local Galois characters. -/
theorem quarter_auxiliary_mixed_real_inertia
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
        (∀ x : ↥(full N ⊔ real (p^k)),
          σ (IntermediateField.inclusion h x) =
            IntermediateField.inclusion h x) ∧
        (∀ a : RingOfIntegers (full (p^k*N)),
          RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P) ∧
        σ (root (p^k*N)^N) ≠ root (p^k*N)^N := by
  let K := full (p^k*N)
  let r := p^k
  have hN : zeta N ∈ K :=
    primitive_divisor_mem N (p^k*N) ⟨p^k, Nat.mul_comm (p^k) N⟩
  have hr' : zeta r ∈ K :=
    primitive_divisor_mem (p^k) (p^k*N) ⟨N,rfl⟩
  have hNle : full N ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    exact hN
  have hRle : real r ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    exact K.add_mem hr' (K.inv_mem hr')
  have hA : full N ⊔ real r ≤ K := sup_le hNle hRle
  obtain ⟨σ,hfix,hinv,hreal,hI,hne⟩ :=
    quarter_auxiliary_nontrivial_inertia_at_prime p k N hr hc P hp
  refine ⟨hA,σ,?_,hI,hne⟩
  let A := full N ⊔ real r
  let S : Set Qbar := {zeta N, zeta r + (zeta r)⁻¹}
  have hAS : A = IntermediateField.adjoin ℚ S := by
    apply le_antisymm
    · apply sup_le
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact IntermediateField.subset_adjoin ℚ S (by simp [S])
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact IntermediateField.subset_adjoin ℚ S (by simp [S])
    · apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (le_sup_left : full N ≤ A)
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      · exact (le_sup_right : real r ≤ A)
          (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hS : IntermediateField.adjoin ℚ S ≤ K := hAS ▸ hA
  let i := IntermediateField.inclusion hS
  let xN : K := ⟨zeta N,hN⟩
  let xr : K := ⟨zeta r,hr'⟩
  have hxN : xN^N = 1 := by
    apply Subtype.ext
    exact (zeta_primitive N).pow_eq_one
  have hxr : xr^(p^k) = 1 := by
    apply Subtype.ext
    exact (zeta_primitive r).pow_eq_one
  have he : σ.toAlgHom.comp i = i := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change σ xN = xN
      exact hfix _ hxN
    · change σ (xr+xr⁻¹) = xr+xr⁻¹
      exact hreal _ hxr
  intro x
  let y : IntermediateField.adjoin ℚ S := ⟨x,hAS ▸ x.property⟩
  exact AlgHom.congr_fun he y

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- The actual mixed auxiliary field is quadratic over the mixed real
compositum, at every positive prime-power depth with p^k > 2.
Use the prime-to-p compositum identity and the already proved pure
cyclotomic quadratic degree. The finite inertia witness rules out
degree one. Relative ramification and completion comparison follow
as separate obligations. -/
theorem quarter_auxiliary_mixed_real_degree
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    (full N ⊔ real (p^k)).relfinrank (full (p^k*N)) = 2 := by
  let r := p^k
  let A := full N ⊔ real r
  let K := full (p^k*N)
  obtain ⟨hA,σ,hfix,hI,hne⟩ :=
    quarter_auxiliary_mixed_real_inertia p k N hr hc P hp
  have hN : zeta N ∈ K :=
    primitive_divisor_mem N (p^k*N) ⟨p^k, Nat.mul_comm (p^k) N⟩
  have hR : zeta r ∈ K :=
    primitive_divisor_mem (p^k) (p^k*N) ⟨N,rfl⟩
  have hcomp : full r ⊔ full N = K := by
    apply le_antisymm
    · apply sup_le
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact hR
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact hN
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro x rfl
      have hz : IsPrimitiveRoot (zeta r * zeta N) (p^k*N) := by
        apply IsPrimitiveRoot.iff_orderOf.mpr
        have hc' : (orderOf (zeta r)).Coprime (orderOf (zeta N)) := by
          rw [← (zeta_primitive r).eq_orderOf, ← (zeta_primitive N).eq_orderOf]
          exact hc
        rw [(Commute.all (zeta r) (zeta N)).orderOf_mul_eq_mul_orderOf_of_coprime hc',
          ← (zeta_primitive r).eq_orderOf, ← (zeta_primitive N).eq_orderOf]
      obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one (zeta_primitive (p^k*N)).pow_eq_one
      have hzr : zeta r ∈ full r :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      have hzN : zeta N ∈ full N :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      rw [← hj]
      have hm := (full r ⊔ full N).mul_mem
        ((le_sup_left : full r ≤ full r ⊔ full N) hzr)
        ((le_sup_right : full N ≤ full r ⊔ full N) hzN)
      change (zeta r * zeta N) ^ j ∈ (full r ⊔ full N : IntermediateField ℚ Qbar)
      first
      | exact (full r ⊔ full N).pow_mem hm j
      | simpa only [zpow_natCast] using (full r ⊔ full N).pow_mem hm (j : ℤ)
      | exact (full r ⊔ full N).zpow_mem hm j
  -- Work with the actual simple extension, avoiding the compositum-rank
  -- inequality added to Mathlib after the pinned revision.
  have hAK : A ⊔ full r = K := by
    change (full N ⊔ real r) ⊔ full r = K
    rw [sup_assoc, sup_eq_right.mpr (real_le_full r), sup_comm]
    exact hcomp
  have hJ : IntermediateField.adjoin A ({zeta r} : Set Qbar) =
      IntermediateField.extendScalars hA := by
    have hres : (IntermediateField.adjoin A ({zeta r} : Set Qbar)).restrictScalars ℚ = K := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      exact hAK
    ext x
    change x ∈ (IntermediateField.adjoin A ({zeta r} : Set Qbar)).restrictScalars ℚ ↔ x ∈ K
    rw [hres]
  have hsum : zeta r + (zeta r)⁻¹ ∈ A := by
    apply (le_sup_right : real r ≤ A)
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  let c : A := ⟨zeta r + (zeta r)⁻¹, hsum⟩
  let q : Polynomial A := Polynomial.X^2 - Polynomial.C c * Polynomial.X + 1
  have hz0 : zeta r ≠ 0 := by
    intro hz
    have hh := (zeta_primitive r).pow_eq_one
    rw [hz, zero_pow (NeZero.ne r)] at hh
    exact zero_ne_one hh
  have hqroot : Polynomial.aeval (zeta r) q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, map_one,
      Polynomial.aeval_X, Polynomial.aeval_C]
    change (zeta r)^2 - (zeta r + (zeta r)⁻¹) * zeta r + 1 = 0
    have hi := inv_mul_cancel₀ hz0
    linear_combination -hi
  have hqcoeff : q.coeff 2 = 1 := by
    have hone : (1 : Polynomial A).coeff 2 = 0 := by
      simp only [Polynomial.coeff_one, Nat.reduceEqDiff, if_false]
    change ((Polynomial.X : Polynomial A)^2 - Polynomial.C c * Polynomial.X + 1).coeff 2 = 1
    rw [Polynomial.coeff_add, hone, add_zero]
    simp [Polynomial.coeff_X_pow]
  have hqne : q ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hqcoeff
    exact zero_ne_one hqcoeff
  have hqdeg : q.natDegree ≤ 2 := by
    have hmul : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hs : ((Polynomial.X : Polynomial A)^2 - Polynomial.C c * Polynomial.X).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hmul.trans (by decide)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hs (by simp))
  have hmin : (minpoly A (zeta r)).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd A (zeta r) hqroot) hqne).trans hqdeg
  have hub : A.relfinrank K ≤ 2 := by
    have hint : IsIntegral A (zeta r) := by
      refine ⟨q, ?_, hqroot⟩
      have hd : q.natDegree = 2 := le_antisymm hqdeg
        (Polynomial.le_natDegree_of_ne_zero (by rw [hqcoeff]; exact one_ne_zero))
      change q.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, hd, hqcoeff]
    rw [IntermediateField.relfinrank_eq_finrank_of_le hA, ← hJ,
      IntermediateField.adjoin.finrank hint]
    exact hmin
  have hpos : A.relfinrank K ≠ 0 := by
    intro hz
    have he := IntermediateField.finrank_bot_mul_relfinrank hA
    rw [hz, mul_zero] at he
    exact (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K))) he.symm
  have hnotone : A.relfinrank K ≠ 1 := by
    intro he
    have hKA : K ≤ A := IntermediateField.relfinrank_eq_one_iff.mp he
    let x : K := root (p^k*N)^N
    let y : A := ⟨x,hKA x.property⟩
    have hxy : IntermediateField.inclusion hA y = x := rfl
    exact hne (by simpa only [hxy] using hfix y)
  change A.relfinrank K = 2
  change A.relfinrank K ≤ 2 at hub
  omega

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- Actual relative inertia group of the mixed cyclotomic extension
over the mixed real subfield, using the inclusion algebra and the
action on the actual ring of integers. -/
theorem quarter_auxiliary_mixed_real_inertia_card
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      letI : Algebra ↥(full N ⊔ real (p^k)) ↥(full (p^k*N)) :=
        (IntermediateField.inclusion h).toRingHom.toAlgebra
      Nat.card ↥(Ideal.inertia
        (↥(full (p^k*N)) ≃ₐ[↥(full N ⊔ real (p^k))] ↥(full (p^k*N))) P) = 2 := by
  classical
  let A := full N ⊔ real (p^k)
  let K := full (p^k*N)
  obtain ⟨hA,σ,hfix,hI,hne⟩ :=
    quarter_auxiliary_mixed_real_inertia p k N hr hc P hp
  refine ⟨hA,?_⟩
  letI : Algebra A K := (IntermediateField.inclusion hA).toRingHom.toAlgebra
  change Nat.card ↥(Ideal.inertia (K ≃ₐ[A] K) P) = 2
  haveI : IsScalarTower ℚ A K := by
    first
    | exact IsScalarTower.of_algebraMap_eq' rfl
    | apply IsScalarTower.of_algebraMap_eq
      intro x
      rfl
  have hd : Module.finrank A K = 2 := by
    have h := quarter_auxiliary_mixed_real_degree p k N hr hc P hp
    rw [IntermediateField.relfinrank_eq_finrank_of_le hA] at h
    exact h
  letI : FiniteDimensional A K := by
    first
    | exact FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
    | exact FiniteDimensional.right ℚ A K
    | infer_instance
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois ({p^k*N} : Set ℕ) ℚ K
  letI : IsGalois A K := IsGalois.tower_top_of_isGalois ℚ A K
  let G := K ≃ₐ[A] K
  let τ : G :=
    { σ.toRingEquiv with
      commutes' := fun x => hfix x }
  have ht : τ ≠ 1 := by
    intro h
    apply hne
    have he := congrArg (fun e : G => e (root (p^k*N)^N)) h
    exact he
  have hτ : τ ∈ Ideal.inertia G P := by
    apply Ideal.mem_inertia.mpr
    intro a
    change RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P
    exact hI a
  have hG : Nat.card G = 2 := by
    rw [IsGalois.card_aut_eq_finrank A K, hd]
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  let I := Ideal.inertia G P
  have hu : Nat.card I ≤ Nat.card G :=
    Nat.card_le_card_of_injective (fun x : I => (x : G)) Subtype.val_injective
  let a : I := ⟨τ,hτ⟩
  have ha : a ≠ 1 := by
    intro h
    exact ht (congrArg (fun x : I => (x : G)) h)
  letI : Nontrivial I := ⟨⟨a,1,ha⟩⟩
  have hl : 1 < Nat.card I := Finite.one_lt_card
  change Nat.card I = 2
  omega

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- The actual mixed auxiliary extension is totally ramified at every
prime above p. Apply the ideal-theoretic inertia cardinality comparison
to the canonical ring-of-integers algebra, not an assumed local index. -/
theorem quarter_auxiliary_mixed_real_ramification
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      letI : Algebra ↥(full N ⊔ real (p^k)) ↥(full (p^k*N)) :=
        (IntermediateField.inclusion h).toRingHom.toAlgebra
      P.ramificationIdx (RingOfIntegers ↥(full N ⊔ real (p^k))) = 2 ∧
      P.inertiaDeg (RingOfIntegers ↥(full N ⊔ real (p^k))) = 1 := by
  classical
  let A := full N ⊔ real (p^k)
  let K := full (p^k*N)
  obtain ⟨hA,hI⟩ := quarter_auxiliary_mixed_real_inertia_card p k N hr hc P hp
  refine ⟨hA,?_⟩
  letI : Algebra A K := (IntermediateField.inclusion hA).toRingHom.toAlgebra
  change P.ramificationIdx (RingOfIntegers A) = 2 ∧
    P.inertiaDeg (RingOfIntegers A) = 1
  haveI : IsScalarTower ℚ A K := by
    first
    | exact IsScalarTower.of_algebraMap_eq' rfl
    | apply IsScalarTower.of_algebraMap_eq
      intro x
      rfl
  have hd : Module.finrank A K = 2 := by
    have h := quarter_auxiliary_mixed_real_degree p k N hr hc P hp
    rw [IntermediateField.relfinrank_eq_finrank_of_le hA] at h
    exact h
  letI : FiniteDimensional A K := by
    first
    | exact FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
    | exact FiniteDimensional.right ℚ A K
    | infer_instance
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois ({p^k*N} : Set ℕ) ℚ K
  letI : IsGalois A K := IsGalois.tower_top_of_isGalois ℚ A K
  let R := RingOfIntegers A
  let S := RingOfIntegers K
  let G := K ≃ₐ[A] K
  have hG : Nat.card G = 2 := by
    rw [IsGalois.card_aut_eq_finrank A K, hd]
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  let q : Ideal R := P.under R
  letI : P.LiesOver q := ⟨rfl⟩
  letI : q.IsPrime := by
    change (P.comap (algebraMap R S)).IsPrime
    infer_instance
  have hpq : (p : R) ∈ q := by
    change algebraMap R S (p : R) ∈ P
    rw [map_natCast]
    exact hp
  have hq : q ≠ ⊥ := by
    intro hz
    rw [hz] at hpq
    have hz' : (p : R) = 0 := by simpa using hpq
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hz'
  letI : NeZero q := ⟨hq⟩
  have hcI : Nat.card ↥(Ideal.inertia G P) = 2 := hI
  -- Use the same action on integers as in the inertia cardinality calculation.
  letI : NumberField K := NumberField.of_module_finite ℚ K
  letI : NumberField A := NumberField.of_tower ℚ K A
  letI : Module.Finite R S := IsIntegralClosure.finite R A K S
  letI : IsGaloisGroup G R S := IsGaloisGroup.of_isFractionRing G R S A K
  have heIn : q.ramificationIdxIn S = 2 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := G) q P).symm.trans hcI
  have he : P.ramificationIdx R = 2 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx q P G).symm.trans heIn
  have hprod := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q S G
  rw [heIn, hG, Ideal.inertiaDegIn_eq_inertiaDeg q P G] at hprod
  have hf : P.inertiaDeg R = 1 := by
    have hmul : (q.primesOver S).ncard * P.inertiaDeg R = 1 := by
      have hh : 2 * ((q.primesOver S).ncard * P.inertiaDeg R) = 2 := by
        calc
          2 * ((q.primesOver S).ncard * P.inertiaDeg R) =
              (q.primesOver S).ncard * (2 * P.inertiaDeg R) := by ac_rfl
          _ = 2 := hprod
      omega
    exact Nat.dvd_one.mp ⟨(q.primesOver S).ncard, by simpa [Nat.mul_comm] using hmul.symm⟩
  exact ⟨he,hf⟩

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- The actual nontrivial relative inertia automorphism preserves every
power of the prime ideal of the ring of integers. In particular it
preserves the prime-adic filtration, rather than just the first residue
map. This is the integral continuity bridge for the local completion. -/
theorem quarter_auxiliary_mixed_real_adic_filtration
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
        (∀ x : ↥(full N ⊔ real (p^k)),
          σ (IntermediateField.inclusion h x) =
            IntermediateField.inclusion h x) ∧
        (∀ a : RingOfIntegers (full (p^k*N)),
          RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P) ∧
        σ (root (p^k*N)^N) ≠ root (p^k*N)^N ∧
        (∀ (j : ℕ) (a : RingOfIntegers (full (p^k*N))),
          RingOfIntegers.mapRingHom σ.toRingHom a ∈ P^j ↔ a ∈ P^j) := by
  classical
  obtain ⟨hA,σ,hfix,hI,hne⟩ :=
    quarter_auxiliary_mixed_real_inertia p k N hr hc P hp
  refine ⟨hA,σ,hfix,hI,hne,?_⟩
  let K := full (p^k*N)
  let S := RingOfIntegers K
  let f : S →+* S := RingOfIntegers.mapRingHom σ.toRingHom
  let g : S →+* S := RingOfIntegers.mapRingHom σ.symm.toRingHom
  have hfg : ∀ a : S, f (g a) = a := by
    intro a
    apply Subtype.ext
    change σ (σ.symm (a : K)) = (a : K)
    exact σ.apply_symm_apply _
  have hgf : ∀ a : S, g (f a) = a := by
    intro a
    apply Subtype.ext
    change σ.symm (σ (a : K)) = (a : K)
    exact σ.symm_apply_apply _
  have hsur : Function.Surjective f := fun a => ⟨g a,hfg a⟩
  have hinj : Function.Injective f := by
    intro a b hab
    simpa only [hgf] using congrArg g hab
  have hmem : ∀ a : S, f a ∈ P ↔ a ∈ P := by
    intro a
    have hdiff : f a - a ∈ P := hI a
    constructor
    · intro ha
      have hh := P.sub_mem ha hdiff
      convert hh using 1 <;> ring
    · intro ha
      have hh := P.add_mem hdiff ha
      convert hh using 1 <;> ring
  have hmap : P.map f = P := by
    ext a
    rw [Ideal.mem_map_iff_of_surjective f hsur]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (hmem b).2 hb
    · intro ha
      exact ⟨g a,(hmem (g a)).1 (by rw [hfg]; exact ha),hfg a⟩
  intro j a
  have hpow : (P^j).map f = P^j := by
    rw [Ideal.map_pow,hmap]
  change f a ∈ P^j ↔ a ∈ P^j
  constructor
  · intro ha
    have hm : f a ∈ (P^j).map f := hpow.symm ▸ ha
    obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective f hsur).1 hm
    exact (hinj he) ▸ hb
  · intro ha
    have hm : f a ∈ (P^j).map f := Ideal.mem_map_of_mem f ha
    exact hpow ▸ hm

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField IsDedekindDomain
noncomputable section

/-- The same actual relative inertia automorphism is isometric for the
prime-adic field valuation. The integral part uses all powers of the
specified prime; the field part uses the actual fraction field. -/
theorem quarter_auxiliary_mixed_real_valuation
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    letI : NumberField ↥(full (p^k*N)) :=
      NumberField.of_module_finite ℚ ↥(full (p^k*N))
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      ∃ v : HeightOneSpectrum (RingOfIntegers (full (p^k*N))),
        v.asIdeal = P ∧
        ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
          (∀ x : ↥(full N ⊔ real (p^k)),
            σ (IntermediateField.inclusion h x) =
              IntermediateField.inclusion h x) ∧
          (∀ a : RingOfIntegers (full (p^k*N)),
            RingOfIntegers.mapRingHom σ.toRingHom a - a ∈ P) ∧
          σ (root (p^k*N)^N) ≠ root (p^k*N)^N ∧
          (∀ x : ↥(full (p^k*N)),
            v.valuation ↥(full (p^k*N)) (σ x) =
              v.valuation ↥(full (p^k*N)) x) := by
  classical
  let K := full (p^k*N)
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let S := RingOfIntegers K
  obtain ⟨hA,σ,hfix,hI,hne,hpow⟩ :=
    quarter_auxiliary_mixed_real_adic_filtration p k N hr hc P hp
  have hP : P ≠ ⊥ := by
    intro hz
    rw [hz] at hp
    have hz' : (p : S) = 0 := by simpa using hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hz'
  let v : HeightOneSpectrum S := ⟨P, inferInstance, hP⟩
  refine ⟨hA,v,rfl,σ,hfix,hI,hne,?_⟩
  let f : S →+* S := RingOfIntegers.mapRingHom σ.toRingHom
  have hcomm (a : S) :
      algebraMap S K (f a) = σ (algebraMap S K a) := by
    rfl
  have hi (a : S) : v.intValuation (f a) = v.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have hfa : f a ≠ 0 := by
      intro hz
      -- Use the inverse automorphism on the actual ring of integers.
      -- This avoids the expensive FaithfulSMul search on the cyclotomic field.
      have hh : RingOfIntegers.mapRingHom σ.symm.toRingHom (f a) = a := by
        apply Subtype.ext
        change σ.symm (σ (a : K)) = (a : K)
        exact σ.symm_apply_apply _
      exact ha (by simpa only [hz, map_zero] using hh.symm)
    have hth (n : ℕ) :
        v.intValuation (f a) ≤ WithZero.exp (-(n : ℤ)) ↔
          v.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
      rw [v.intValuation_le_pow_iff_mem, v.intValuation_le_pow_iff_mem]
      change f a ∈ P^n ↔ a ∈ P^n
      exact hpow n a
    let na : ℕ :=
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a} : Ideal S)).factors
    let nb : ℕ :=
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {f a} : Ideal S)).factors
    have ea : v.intValuation a = WithZero.exp (-(na : ℤ)) :=
      v.intValuation_if_neg ha
    have eb : v.intValuation (f a) = WithZero.exp (-(nb : ℤ)) :=
      v.intValuation_if_neg hfa
    apply le_antisymm
    · rw [ea]
      exact (hth na).2 (le_of_eq ea)
    · rw [eb]
      exact (hth nb).1 (le_of_eq eb)
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective S x
  rw [map_div₀, ← hcomm a, ← hcomm b, map_div₀, map_div₀]
  -- Normalize both sides to the same fraction-field alias first.
  -- The extension identity is propositional, not definitional.
  change (v.valuation K) (algebraMap S K (f a)) /
      (v.valuation K) (algebraMap S K (f b)) =
      (v.valuation K) (algebraMap S K a) /
        (v.valuation K) (algebraMap S K b)
  simp only [v.valuation_of_algebraMap, hi]

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField IsDedekindDomain
noncomputable section

/-- Extend the actual nontrivial relative inertia automorphism to the
completion for the chosen height-one prime. The valuation identity is
supplied by the independently checked preceding theorem. The completion
is the uniform completion of the field with its valuation topology. -/
theorem quarter_auxiliary_mixed_real_completion
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    letI : NumberField ↥(full (p^k*N)) :=
      NumberField.of_module_finite ℚ ↥(full (p^k*N))
    ∃ h : full N ⊔ real (p^k) ≤ full (p^k*N),
      ∃ v : HeightOneSpectrum (RingOfIntegers (full (p^k*N))),
        v.asIdeal = P ∧
        ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
          ∃ τ : (v.valuation ↥(full (p^k*N))).Completion ≃+*
                (v.valuation ↥(full (p^k*N))).Completion,
            (∀ x : ↥(full (p^k*N)),
              τ (x : (v.valuation ↥(full (p^k*N))).Completion) =
                (σ x : (v.valuation ↥(full (p^k*N))).Completion)) ∧
            (∀ x : ↥(full N ⊔ real (p^k)),
              τ (IntermediateField.inclusion h x :
                (v.valuation ↥(full (p^k*N))).Completion) =
                (IntermediateField.inclusion h x :
                  (v.valuation ↥(full (p^k*N))).Completion)) ∧
            τ (root (p^k*N)^N : (v.valuation ↥(full (p^k*N))).Completion) ≠
              (root (p^k*N)^N : (v.valuation ↥(full (p^k*N))).Completion) := by
  classical
  let K := full (p^k*N)
  letI : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨hA,v,hP,σ,hfix,hI,hne,hv⟩ :=
    quarter_auxiliary_mixed_real_valuation p k N hr hc P hp
  let w := v.valuation K
  let E := WithVal w
  let f : E ≃+* E := WithVal.congr w w σ.toRingEquiv
  have hf (x : E) : WithVal.valuation w (f x) = WithVal.valuation w x := by
    change w (σ x.ofVal) = w x.ofVal
    exact hv _
  have hf' (x : E) : WithVal.valuation w (f.symm x) = WithVal.valuation w x := by
    simpa only [RingEquiv.apply_symm_apply] using (hf (f.symm x)).symm
  have huc (e : E ≃+* E)
      (he : ∀ x : E, WithVal.valuation w (e x) = WithVal.valuation w x) :
      UniformContinuous e := by
    let b := Valued.hasBasis_uniformity E (WithZero (Multiplicative ℤ))
    unfold UniformContinuous
    apply (b.tendsto_iff b).2
    intro γ _
    refine ⟨γ,trivial,?_⟩
    intro z hz
    change (WithVal.valuation w).restrict (e z.2 - e z.1) < ↑γ
    change (WithVal.valuation w).restrict (z.2 - z.1) < ↑γ at hz
    rw [← map_sub]
    have heq : (WithVal.valuation w).restrict (e (z.2 - z.1)) =
        (WithVal.valuation w).restrict (z.2 - z.1) := by
      rw [Valuation.restrict_inj]
      exact he _
    rwa [heq]
  have hu := huc f hf
  have hu' := huc f.symm hf'
  let τ : w.Completion ≃+* w.Completion :=
    UniformSpace.Completion.mapRingEquiv f hu.continuous hu'.continuous
  have hτ (x : K) : τ (x : w.Completion) = (σ x : w.Completion) := by
    change τ (WithVal.toVal w x : w.Completion) =
      (WithVal.toVal w (σ x) : w.Completion)
    rw [UniformSpace.Completion.mapRingEquiv_apply,
      UniformSpace.Completion.map_coe hu]
    rfl
  refine ⟨hA,v,hP,σ,τ,hτ,?_,?_⟩
  · intro x
    rw [hτ, hfix]
  · -- The statement elaborates the power in the completion. Move it
    -- through the actual completion ring hom before using hτ.
    let j : E →+* w.Completion := UniformSpace.Completion.coeRingHom
    have hpw : j (WithVal.toVal w (root (p^k*N)^N)) =
        (j (WithVal.toVal w (root (p^k*N))))^N := by
      rw [WithVal.toVal_pow, map_pow]
    change τ ((j (WithVal.toVal w (root (p^k*N))))^N) ≠
      (j (WithVal.toVal w (root (p^k*N))))^N
    rw [← hpw]
    change τ ((root (p^k*N)^N : K) : w.Completion) ≠
      ((root (p^k*N)^N : K) : w.Completion)
    rw [hτ]
    intro heq
    apply hne
    exact WithVal.toVal_injective w
      (UniformSpace.Completion.coe_injective E heq)

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField
noncomputable section

/-- Finite inertia lifts in an actual tower of Galois number fields.
The kernel-invariance hypothesis of the integral inertia restriction
theorem is discharged using the relative Galois action on integers,
rather than assumed. This is the finite satisfiability step needed
for the absolute-inertia compactness construction. -/
theorem finite_galois_inertia_restriction_lift
    (K L M : Type*) [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [NumberField M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K M] [IsGalois K L] [IsGalois K M]
    (P : Ideal (RingOfIntegers L)) (Q : Ideal (RingOfIntegers M))
    [Q.IsPrime] [Q.LiesOver P]
    (σ : L ≃ₐ[K] L) (hσ : σ ∈ Ideal.inertia (L ≃ₐ[K] L) P) :
    ∃ τ : M ≃ₐ[K] M, τ ∈ Ideal.inertia (M ≃ₐ[K] M) Q ∧
      AlgEquiv.restrictNormalHom L τ = σ := by
  classical
  let G := M ≃ₐ[K] M
  let G' := L ≃ₐ[K] L
  let R := RingOfIntegers L
  let S := RingOfIntegers M
  let f : G →* G' := AlgEquiv.restrictNormalHom L
  letI : Fintype G := AlgEquiv.fintype K M
  letI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  letI : IsGaloisGroup (M ≃ₐ[L] M) R S :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[L] M) R S L M
  haveI : Algebra.IsInvariant R S f.ker := by
    constructor
    intro b hb
    apply Algebra.IsInvariant.isInvariant (G := M ≃ₐ[L] M) b
    intro g
    let g' : G :=
      { g.toRingEquiv with
        commutes' := fun x => by
          rw [IsScalarTower.algebraMap_apply K L M]
          exact g.commutes (algebraMap K L x) }
    have hg' : g' ∈ f.ker := by
      change f g' = 1
      apply AlgEquiv.ext
      intro x
      apply (algebraMap L M).injective
      change algebraMap L M (g'.restrictNormal L x) = algebraMap L M x
      rw [g'.restrictNormal_commutes L x]
      exact g.commutes x
    exact hb ⟨g', hg'⟩
  have hf : Function.Surjective f :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := M)
  have hcompat (g : G) (x : R) :
      algebraMap R S (f g • x) = g • algebraMap R S x := by
    apply Subtype.ext
    change algebraMap L M (g.restrictNormal L (x : L)) =
      g (algebraMap L M (x : L))
    exact g.restrictNormal_commutes L (x : L)
  have hmap : (Ideal.inertia G Q).map f = Ideal.inertia G' P :=
    Ideal.map_inertia_of_surjective f f.ker P Q hf le_rfl hcompat
  have hs : σ ∈ (Ideal.inertia G Q).map f := hmap.symm ▸ hσ
  obtain ⟨τ, hτ, heq⟩ := hs
  exact ⟨τ, hτ, heq⟩

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients AbsoluteFrobeniusCompactness
noncomputable section

/-- Lift a finite inertia element to an actual absolute Galois element
satisfying every finite inertia condition at the contractions of a
prime in the integral closure. The identification with completed local
inertia is a further obligation. -/
theorem absolute_finite_inertia_lift
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (j₀ : FiniteNormal K)
    (σ : extension K j₀ ≃ₐ[K] extension K j₀)
    (hσ : σ ∈ Ideal.inertia (extension K j₀ ≃ₐ[K] extension K j₀)
      (Ideal.under (RingOfIntegers (extension K j₀)) Q)) :
    ∃ f : AbsGal K, restriction K j₀ f = σ ∧
      ∀ j : FiniteNormal K, restriction K j f ∈
        Ideal.inertia (extension K j ≃ₐ[K] extension K j)
          (Ideal.under (RingOfIntegers (extension K j)) Q) := by
  classical
  let P (j : FiniteNormal K) : Ideal (RingOfIntegers (extension K j)) :=
    Ideal.under (RingOfIntegers (extension K j)) Q
  let C (j : FiniteNormal K) : Set (extension K j ≃ₐ[K] extension K j) :=
    {g | g ∈ Ideal.inertia (extension K j ≃ₐ[K] extension K j) (P j) ∧
      ∀ h : j = j₀, (h ▸ g : extension K j₀ ≃ₐ[K] extension K j₀) = σ}
  have hfin (s : Finset (FiniteNormal K)) :
      ∃ f : AbsGal K, ∀ j ∈ s, restriction K j f ∈ C j := by
    obtain ⟨m,hm⟩ := finite_common_extension K (insert j₀ s)
    have h₀ := hm j₀ (Finset.mem_insert_self j₀ s)
    let L := extension K j₀
    let M := extension K m
    letI : Algebra L M := (IntermediateField.inclusion h₀).toRingHom.toAlgebra
    haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    haveI : (P m).IsPrime := by
      dsimp [P]
      infer_instance
    haveI : (P m).LiesOver (P j₀) := by
      constructor
      ext a
      rfl
    obtain ⟨τ,hτ,hrest⟩ :=
      finite_galois_inertia_restriction_lift K L M (P j₀) (P m) σ hσ
    obtain ⟨f,hf⟩ := restriction_surjective K m τ
    have hfm (x : M) :
        (τ x : AlgebraicClosure K) = f (x : AlgebraicClosure K) := by
      rw [← hf]
      exact f.restrictNormal_commutes M x
    have hf₀ : restriction K j₀ f = σ := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap L (AlgebraicClosure K)).injective
      change ((restriction K j₀ f) x : AlgebraicClosure K) =
        (σ x : AlgebraicClosure K)
      have hcomm : ((restriction K j₀ f) x : AlgebraicClosure K) =
          f (x : AlgebraicClosure K) := f.restrictNormal_commutes L x
      rw [hcomm]
      have hh := τ.restrictNormal_commutes L x
      change algebraMap L M (AlgEquiv.restrictNormalHom L τ x) =
        τ (algebraMap L M x) at hh
      rw [hrest] at hh
      have hc := congrArg (fun y : M => (y : AlgebraicClosure K)) hh
      change (σ x : AlgebraicClosure K) =
        (τ (algebraMap L M x) : AlgebraicClosure K) at hc
      rw [hfm] at hc
      exact hc.symm
    refine ⟨f,?_⟩
    intro j hj
    change restriction K j f ∈ Ideal.inertia _ (P j) ∧ _
    constructor
    · apply Ideal.mem_inertia.mpr
      intro a
      have hjm := hm j (Finset.mem_insert_of_mem hj)
      let i : extension K j →ₐ[K] M := IntermediateField.inclusion hjm
      let b : RingOfIntegers M := RingOfIntegers.mapRingHom i.toRingHom a
      have hb := Ideal.mem_inertia.mp hτ b
      change RingOfIntegers.mapRingHom τ.toRingHom b - b ∈ P m at hb
      change RingOfIntegers.mapRingHom (restriction K j f).toRingHom a - a ∈ P j
      change algebraMap (RingOfIntegers (extension K j))
        (RingOfIntegers (AlgebraicClosure K))
          (RingOfIntegers.mapRingHom (restriction K j f).toRingHom a - a) ∈ Q
      change algebraMap (RingOfIntegers M) (RingOfIntegers (AlgebraicClosure K))
        (RingOfIntegers.mapRingHom τ.toRingHom b - b) ∈ Q at hb
      have heq :
          algebraMap (RingOfIntegers (extension K j))
            (RingOfIntegers (AlgebraicClosure K))
              (RingOfIntegers.mapRingHom (restriction K j f).toRingHom a - a) =
          algebraMap (RingOfIntegers M) (RingOfIntegers (AlgebraicClosure K))
            (RingOfIntegers.mapRingHom τ.toRingHom b - b) := by
        apply Subtype.ext
        change ((restriction K j f) (a : extension K j) : AlgebraicClosure K) -
          (a : AlgebraicClosure K) = (τ (b : M) : AlgebraicClosure K) -
            (b : AlgebraicClosure K)
        rw [hfm]
        have hcomm : ((restriction K j f) (a : extension K j) : AlgebraicClosure K) =
            f (a : AlgebraicClosure K) :=
          f.restrictNormal_commutes (extension K j) (a : extension K j)
        rw [hcomm]
        have hbval : (b : AlgebraicClosure K) = (a : AlgebraicClosure K) := by
          change ((i (a : extension K j) : M) : AlgebraicClosure K) =
            (a : AlgebraicClosure K)
          rfl
        rw [hbval]
      rwa [heq]
    · intro h
      subst j
      exact hf₀
  obtain ⟨f,hf⟩ := simultaneous_lift K C hfin
  refine ⟨f,(hf j₀).2 rfl,?_⟩
  intro j
  exact (hf j).1

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients AbsoluteFrobeniusCompactness
noncomputable section

/-- The finite inertia conditions imply the actual congruence on the
entire integral closure in the algebraic closure, rather than only on
a fixed finite quotient. This is the absolute global inertia witness;
comparison with the completed local absolute Galois group is separate. -/
theorem absolute_inertia_residue_lift
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (j₀ : FiniteNormal K)
    (σ : extension K j₀ ≃ₐ[K] extension K j₀)
    (hσ : σ ∈ Ideal.inertia (extension K j₀ ≃ₐ[K] extension K j₀)
      (Ideal.under (RingOfIntegers (extension K j₀)) Q)) :
    ∃ f : AbsGal K, restriction K j₀ f = σ ∧
      ∀ a : RingOfIntegers (AlgebraicClosure K),
        RingOfIntegers.mapRingHom f.toRingHom a - a ∈ Q := by
  classical
  obtain ⟨f,hf,hI⟩ := absolute_finite_inertia_lift K Q j₀ σ hσ
  refine ⟨f,hf,?_⟩
  intro a
  let s : Set (AlgebraicClosure K) := {(a : AlgebraicClosure K)}
  letI : Finite s := by dsimp [s]; infer_instance
  let L := FiniteGaloisIntermediateField.adjoin K s
  let j : FiniteNormal K := ⟨L.toIntermediateField, inferInstance, inferInstance⟩
  have ha : (a : AlgebraicClosure K) ∈ j.val := by
    exact FiniteGaloisIntermediateField.subset_adjoin K s (by simp [s])
  let x : extension K j := ⟨(a : AlgebraicClosure K),ha⟩
  have hx : IsIntegral ℤ x := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (A := extension K j)
      (B := AlgebraicClosure K)).mp
    change IsIntegral ℤ (a : AlgebraicClosure K)
    exact a.isIntegral_coe
  let b : RingOfIntegers (extension K j) := ⟨x,hx⟩
  have hb := Ideal.mem_inertia.mp (hI j) b
  change RingOfIntegers.mapRingHom (restriction K j f).toRingHom b - b ∈
    Ideal.under (RingOfIntegers (extension K j)) Q at hb
  change algebraMap (RingOfIntegers (extension K j))
    (RingOfIntegers (AlgebraicClosure K))
      (RingOfIntegers.mapRingHom (restriction K j f).toRingHom b - b) ∈ Q at hb
  have heq : algebraMap (RingOfIntegers (extension K j))
      (RingOfIntegers (AlgebraicClosure K))
        (RingOfIntegers.mapRingHom (restriction K j f).toRingHom b - b) =
      RingOfIntegers.mapRingHom f.toRingHom a - a := by
    apply Subtype.ext
    change ((restriction K j f) (b : extension K j) : AlgebraicClosure K) -
      (b : AlgebraicClosure K) = f (a : AlgebraicClosure K) - (a : AlgebraicClosure K)
    have hcomm :
        ((restriction K j f) (b : extension K j) : AlgebraicClosure K) =
          f ((b : extension K j) : AlgebraicClosure K) :=
      f.restrictNormal_commutes (extension K j) (b : extension K j)
    have hbval : (b : AlgebraicClosure K) = (a : AlgebraicClosure K) := by
      rfl
    calc
      _ = f (b : AlgebraicClosure K) - (b : AlgebraicClosure K) :=
        congrArg (fun z : AlgebraicClosure K => z - (b : AlgebraicClosure K)) hcomm
      _ = _ := congrArg (fun z : AlgebraicClosure K => f z - z) hbval
  rwa [heq] at hb

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients
noncomputable section

/-- The inertia subgroup of the actual absolute Galois action on the
ring of algebraic integers maps onto each contracted finite inertia
subgroup. Both inclusions are proved on actual integral elements.
Comparison with inertia of the completed local field is separate. -/
theorem absolute_inertia_restriction_map
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (j : FiniteNormal K) :
    (Ideal.inertia (AbsGal K) Q).map (restriction K j) =
      Ideal.inertia (extension K j ≃ₐ[K] extension K j)
        (Ideal.under (RingOfIntegers (extension K j)) Q) := by
  classical
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    apply Ideal.mem_inertia.mpr
    intro a
    let b : RingOfIntegers (AlgebraicClosure K) :=
      algebraMap (RingOfIntegers (extension K j))
        (RingOfIntegers (AlgebraicClosure K)) a
    have hb := Ideal.mem_inertia.mp hf b
    change RingOfIntegers.mapRingHom f.toRingHom b - b ∈ Q at hb
    change algebraMap (RingOfIntegers (extension K j))
      (RingOfIntegers (AlgebraicClosure K))
        (RingOfIntegers.mapRingHom (restriction K j f).toRingHom a - a) ∈ Q
    have heq : algebraMap (RingOfIntegers (extension K j))
        (RingOfIntegers (AlgebraicClosure K))
          (RingOfIntegers.mapRingHom (restriction K j f).toRingHom a - a) =
        RingOfIntegers.mapRingHom f.toRingHom b - b := by
      apply Subtype.ext
      change ((restriction K j f) (a : extension K j) : AlgebraicClosure K) -
        (a : AlgebraicClosure K) = f (b : AlgebraicClosure K) - (b : AlgebraicClosure K)
      have hc : ((restriction K j f) (a : extension K j) : AlgebraicClosure K) =
          f (a : AlgebraicClosure K) :=
        f.restrictNormal_commutes (extension K j) (a : extension K j)
      have hba : (b : AlgebraicClosure K) = (a : AlgebraicClosure K) := by rfl
      calc
        _ = f (a : AlgebraicClosure K) - (a : AlgebraicClosure K) :=
          congrArg (fun z : AlgebraicClosure K => z - (a : AlgebraicClosure K)) hc
        _ = _ := congrArg (fun z : AlgebraicClosure K => f z - z) hba.symm
    rwa [heq]
  · intro σ hσ
    obtain ⟨f,hf,hr⟩ := absolute_inertia_residue_lift K Q j σ hσ
    refine ⟨f,?_,hf⟩
    apply Ideal.mem_inertia.mpr
    intro a
    exact hr a

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients
noncomputable section

/-- Actual global inertia separates two finite Galois subextensions when
one has ramification index two and the other index one at the same
contracted prime. This discharges the inertia-witness argument for the
finite extensions once their arithmetic ramification and quadratic
character identifications are supplied. It is not the completed local
Galois comparison or the MPVT modularity-lifting theorem. -/
theorem absolute_inertia_separates_ramified_unramified
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (hq : Ideal.under (RingOfIntegers K) Q ≠ ⊥)
    (jR jU : FiniteNormal K)
    (hr : (Ideal.under (RingOfIntegers (extension K jR)) Q).ramificationIdx
      (RingOfIntegers K) = 2)
    (hu : (Ideal.under (RingOfIntegers (extension K jU)) Q).ramificationIdx
      (RingOfIntegers K) = 1) :
    ∃ f : AbsGal K, f ∈ Ideal.inertia (AbsGal K) Q ∧
      restriction K jR f ≠ 1 ∧ restriction K jU f = 1 := by
  classical
  let R := RingOfIntegers K
  let q : Ideal R := Ideal.under R Q
  letI : q.IsPrime := by dsimp [q]; infer_instance
  letI : NeZero q := ⟨hq⟩
  let P (j : FiniteNormal K) : Ideal (RingOfIntegers (extension K j)) :=
    Ideal.under (RingOfIntegers (extension K j)) Q
  let I (j : FiniteNormal K) :=
    Ideal.inertia (extension K j ≃ₐ[K] extension K j) (P j)
  have hcard (j : FiniteNormal K) :
      Nat.card ↥(I j) = (P j).ramificationIdx R := by
    let L := extension K j
    let S := RingOfIntegers L
    let G := L ≃ₐ[K] L
    letI : (P j).IsPrime := by dsimp [P]; infer_instance
    letI : (P j).LiesOver q := by
      constructor
      ext a
      rfl
    have hgcard : Nat.card G = Module.finrank K L :=
      IsGalois.card_aut_eq_finrank K L
    letI : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hgcard]
      exact ne_of_gt (Module.finrank_pos (R := K) (M := L)))
    letI : Module.Finite R S := IsIntegralClosure.finite R K L S
    letI : IsGaloisGroup G R S := IsGaloisGroup.of_isFractionRing G R S K L
    change Nat.card ↥(Ideal.inertia G (P j)) = (P j).ramificationIdx R
    exact (Ideal.card_inertia_eq_ramificationIdxIn (G := G) q (P j)).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q (P j) G)
  have hR : Nat.card ↥(I jR) = 2 := (hcard jR).trans hr
  have hU : Nat.card ↥(I jU) = 1 := (hcard jU).trans hu
  have hbotU : I jU = ⊥ := Subgroup.eq_bot_of_card_eq _ hU
  have hnon : ∃ σ : extension K jR ≃ₐ[K] extension K jR,
      σ ∈ I jR ∧ σ ≠ 1 := by
    by_contra h
    push_neg at h
    have hb : I jR = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro x hx
      exact Subgroup.mem_bot.mpr (h x hx)
    have hc : Nat.card ↥(I jR) = 1 := by rw [hb]; simp
    omega
  obtain ⟨σ,hσ,hnσ⟩ := hnon
  have hm := absolute_inertia_restriction_map K Q jR
  have hσ' : σ ∈ (Ideal.inertia (AbsGal K) Q).map (restriction K jR) :=
    hm.symm ▸ hσ
  obtain ⟨f,hf,he⟩ := hσ'
  refine ⟨f,hf,fun h => hnσ (he.symm.trans h),?_⟩
  have hu' : restriction K jU f ∈
      (Ideal.inertia (AbsGal K) Q).map (restriction K jU) := ⟨f,hf,rfl⟩
  rw [absolute_inertia_restriction_map K Q jU] at hu'
  change restriction K jU f ∈ I jU at hu'
  rw [hbotU] at hu'
  exact Subgroup.mem_bot.mp hu'

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients
noncomputable section

/-- Lift a prescribed actual finite inertia element while fixing every
integral square root of a rational integer prime to the residue
characteristic, away from two. In particular, the quarter-point
quadratic radicals of 1-t are fixed after scaling by two: their
squares are 3 or 1. The unramified character side is proved directly
from the residue congruence, not assumed as a separate ramification
index. Identification with completed local inertia is still separate. -/
theorem absolute_inertia_lift_fixes_good_square_roots
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (h2 : (2 : RingOfIntegers (AlgebraicClosure K)) ∉ Q)
    (j : FiniteNormal K)
    (σ : extension K j ≃ₐ[K] extension K j)
    (hσ : σ ∈ Ideal.inertia (extension K j ≃ₐ[K] extension K j)
      (Ideal.under (RingOfIntegers (extension K j)) Q)) :
    ∃ f : AbsGal K, f ∈ Ideal.inertia (AbsGal K) Q ∧
      restriction K j f = σ ∧
      ∀ (n : ℕ) (a : RingOfIntegers (AlgebraicClosure K)),
        (n : RingOfIntegers (AlgebraicClosure K)) ∉ Q →
        a * a = n → RingOfIntegers.mapRingHom f.toRingHom a = a := by
  obtain ⟨f,hf,hres⟩ := absolute_inertia_residue_lift K Q j σ hσ
  refine ⟨f, Ideal.mem_inertia.mpr hres, hf, ?_⟩
  intro n a hn ha
  let b := RingOfIntegers.mapRingHom f.toRingHom a
  change b = a
  have hba : b-a ∈ Q := hres a
  have hsq : b*b = a*a := by
    change RingOfIntegers.mapRingHom f.toRingHom a *
      RingOfIntegers.mapRingHom f.toRingHom a = a*a
    rw [← map_mul, ha, map_natCast]
  have hprod : (b-a)*(b+a) = 0 := by
    calc
      _ = b*b-a*a := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have he : b = -a := by
      calc
        b = (b+a)-a := by ring
        _ = -a := by rw [h,zero_sub]
    have hh : -(b-a) = (2 : RingOfIntegers (AlgebraicClosure K))*a := by
      rw [he]
      ring
    have h2a : (2 : RingOfIntegers (AlgebraicClosure K))*a ∈ Q := by
      rw [← hh]
      exact Q.neg_mem hba
    have haQ : a ∈ Q :=
      ((inferInstance : Q.IsPrime).mem_or_mem h2a).resolve_left h2
    have hna : a*a ∈ Q := Q.mul_mem_left a haQ
    exact (hn (ha ▸ hna)).elim

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField AbsoluteGaloisQuotients
noncomputable section

/-- A ramified quadratic generator is negated by one actual absolute
inertia element that simultaneously fixes every good integral quadratic
radical. The ramification index supplies nontrivial finite inertia;
generation of the field by the radical supplies faithfulness of its
sign character. The actual arithmetic generator, prime and local
completion correspondence must still be identified for Proposition 4.6. -/
theorem absolute_inertia_quadratic_radical_separation
    (K : Type*) [Field K] [NumberField K]
    (Q : Ideal (RingOfIntegers (AlgebraicClosure K))) [Q.IsPrime]
    (hq : Ideal.under (RingOfIntegers K) Q ≠ ⊥)
    (h2 : (2 : RingOfIntegers (AlgebraicClosure K)) ∉ Q)
    (j : FiniteNormal K)
    (hr : (Ideal.under (RingOfIntegers (extension K j)) Q).ramificationIdx
      (RingOfIntegers K) = 2)
    (a : extension K j) (c : K)
    (ha : a*a = algebraMap K (extension K j) c)
    (hgen : Algebra.adjoin K ({a} : Set (extension K j)) = ⊤) :
    ∃ f : AbsGal K, f ∈ Ideal.inertia (AbsGal K) Q ∧
      f (a : AlgebraicClosure K) = -(a : AlgebraicClosure K) ∧
      (∀ (n : ℕ) (b : RingOfIntegers (AlgebraicClosure K)),
        (n : RingOfIntegers (AlgebraicClosure K)) ∉ Q →
        b*b = n → RingOfIntegers.mapRingHom f.toRingHom b = b) := by
  classical
  let R := RingOfIntegers K
  let q : Ideal R := Ideal.under R Q
  letI : q.IsPrime := by dsimp [q]; infer_instance
  letI : NeZero q := ⟨hq⟩
  let L := extension K j
  let S := RingOfIntegers L
  let G := L ≃ₐ[K] L
  let P : Ideal S := Ideal.under S Q
  let I := Ideal.inertia G P
  letI : P.IsPrime := by dsimp [P]; infer_instance
  letI : P.LiesOver q := by
    constructor
    ext x
    rfl
  have hgcard : Nat.card G = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank K L
  letI : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hgcard]
    exact ne_of_gt (Module.finrank_pos (R := K) (M := L)))
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : IsGaloisGroup G R S := IsGaloisGroup.of_isFractionRing G R S K L
  have hcard : Nat.card ↥I = 2 := by
    change Nat.card ↥(Ideal.inertia G P) = 2
    exact ((Ideal.card_inertia_eq_ramificationIdxIn (G := G) q P).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx q P G)).trans hr
  have hnon : ∃ σ : G, σ ∈ I ∧ σ ≠ 1 := by
    by_contra h
    push_neg at h
    have hb : I = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro x hx
      exact Subgroup.mem_bot.mpr (h x hx)
    have hc : Nat.card ↥I = 1 := by rw [hb]; simp
    omega
  obtain ⟨σ,hσ,hnσ⟩ := hnon
  have hnfix : σ a ≠ a := by
    intro h
    apply hnσ
    have he : σ.toAlgHom = (1 : G).toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro x hx
      have hx' : x = a := Set.mem_singleton_iff.mp hx
      subst x
      exact h
    apply DFunLike.ext
    intro x
    change σ x = (1 : G) x
    exact congrArg (fun g : L →ₐ[K] L => g x) he
  have hsq : σ a * σ a = a*a := by
    calc
      _ = σ (a*a) := (map_mul σ a a).symm
      _ = σ (algebraMap K L c) := congrArg (fun x : L => σ x) ha
      _ = algebraMap K L c := σ.commutes c
      _ = _ := ha.symm
  have hprod : (σ a-a)*(σ a+a) = 0 := by
    calc
      _ = σ a * σ a - a*a := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hsign : σ a = -a := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact (hnfix (sub_eq_zero.mp h)).elim
    · calc
        σ a = (σ a+a)-a := by ring
        _ = -a := by rw [h,zero_sub]
  obtain ⟨f,hf,he,hgood⟩ :=
    absolute_inertia_lift_fixes_good_square_roots K Q h2 j σ hσ
  refine ⟨f,hf,?_,hgood⟩
  have hcomm : ((restriction K j f) a : AlgebraicClosure K) =
      f (a : AlgebraicClosure K) :=
    f.restrictNormal_commutes (extension K j) a
  calc
    f (a : AlgebraicClosure K) =
        ((restriction K j f) a : AlgebraicClosure K) := hcomm.symm
    _ = (σ a : AlgebraicClosure K) := by rw [he]
    _ = -(a : AlgebraicClosure K) := by rw [hsign]; rfl

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField
noncomputable section

/-- Identify the actual quadratic radical in the mixed cyclotomic
extension. The square lies in the mixed real compositum, adjoining
the radical recovers the full auxiliary field, and actual finite
inertia negates it. Reuses the compositum calculation in
quarter_auxiliary_mixed_real_degree. Transport to the completed local
absolute Galois group remains a separate obligation. -/
theorem quarter_auxiliary_actual_quadratic_generator
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (P : Ideal (RingOfIntegers (full (p^k*N)))) [P.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈ P) :
    let a := zeta (p^k) - (zeta (p^k))⁻¹
    let A := full N ⊔ real (p^k)
    a^2 ∈ A ∧
    A ⊔ IntermediateField.adjoin ℚ ({a} : Set Qbar) = full (p^k*N) ∧
    ∃ ha : a ∈ full (p^k*N),
      ∃ σ : full (p^k*N) ≃ₐ[ℚ] full (p^k*N),
        (∀ b : RingOfIntegers (full (p^k*N)),
          RingOfIntegers.mapRingHom σ.toRingHom b - b ∈ P) ∧
        σ (⟨a,ha⟩ : full (p^k*N)) = -(⟨a,ha⟩ : full (p^k*N)) := by
  classical
  let r := p^k
  let A := full N ⊔ real r
  let K := full (p^k*N)
  let a := zeta r - (zeta r)⁻¹
  change a^2 ∈ A ∧ A ⊔ IntermediateField.adjoin ℚ ({a} : Set Qbar) = K ∧ _
  obtain ⟨hA,_,_,_,_⟩ := quarter_auxiliary_mixed_real_inertia p k N hr hc P hp
  have hN : zeta N ∈ K :=
    primitive_divisor_mem N (p^k*N) ⟨p^k, Nat.mul_comm (p^k) N⟩
  have hR : zeta r ∈ K :=
    primitive_divisor_mem (p^k) (p^k*N) ⟨N,rfl⟩
  have hcomp : full r ⊔ full N = K := by
    apply le_antisymm
    · apply sup_le
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact hR
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        exact hN
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro x rfl
      have hz : IsPrimitiveRoot (zeta r * zeta N) (p^k*N) := by
        apply IsPrimitiveRoot.iff_orderOf.mpr
        have hc' : (orderOf (zeta r)).Coprime (orderOf (zeta N)) := by
          rw [← (zeta_primitive r).eq_orderOf, ← (zeta_primitive N).eq_orderOf]
          exact hc
        rw [(Commute.all (zeta r) (zeta N)).orderOf_mul_eq_mul_orderOf_of_coprime hc',
          ← (zeta_primitive r).eq_orderOf, ← (zeta_primitive N).eq_orderOf]
      obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one (zeta_primitive (p^k*N)).pow_eq_one
      have hzr : zeta r ∈ full r :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      have hzN : zeta N ∈ full N :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      rw [← hj]
      have hm := (full r ⊔ full N).mul_mem
        ((le_sup_left : full r ≤ full r ⊔ full N) hzr)
        ((le_sup_right : full N ≤ full r ⊔ full N) hzN)
      change (zeta r * zeta N) ^ j ∈ (full r ⊔ full N : IntermediateField ℚ Qbar)
      first
      | exact (full r ⊔ full N).pow_mem hm j
      | simpa only [zpow_natCast] using (full r ⊔ full N).pow_mem hm (j : ℤ)
      | exact (full r ⊔ full N).zpow_mem hm j
  have hsum : zeta r + (zeta r)⁻¹ ∈ A := by
    apply (le_sup_right : real r ≤ A)
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hz0 : zeta r ≠ 0 :=
    (zeta_primitive r).ne_zero (NeZero.ne r)
  have hsq : a^2 = (zeta r + (zeta r)⁻¹)^2 - 4 := by
    dsimp [a]
    have hi := mul_inv_cancel₀ hz0
    linear_combination -4 * hi
  have ha : a ∈ K := K.sub_mem hR (K.inv_mem hR)
  refine ⟨?_,?_,ha,?_⟩
  · rw [hsq]
    exact A.sub_mem (by simpa only [pow_two] using A.mul_mem hsum hsum) (A.natCast_mem 4)
  · let B := A ⊔ IntermediateField.adjoin ℚ ({a} : Set Qbar)
    change B = K
    apply le_antisymm
    · exact sup_le hA (IntermediateField.adjoin_le_iff.mpr (by
        rintro x rfl
        exact ha))
    · rw [← hcomp]
      apply sup_le
      · apply IntermediateField.adjoin_le_iff.mpr
        rintro x rfl
        have hs : zeta r + (zeta r)⁻¹ ∈ B :=
          (le_sup_left : A ≤ B) hsum
        have hd : a ∈ B :=
          (le_sup_right : IntermediateField.adjoin ℚ ({a} : Set Qbar) ≤ B)
            (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
        have hm := B.div_mem (B.add_mem hs hd) (B.natCast_mem 2)
        have he : (zeta r + (zeta r)⁻¹ + a) / ((2 : ℕ) : Qbar) = zeta r := by
          dsimp [a]
          norm_num <;> ring
        rw [he] at hm
        exact hm
      · exact (le_sup_left : full N ≤ A).trans (le_sup_left : A ≤ B)
  · obtain ⟨σ,_,hinv,_,hI,_⟩ :=
      quarter_auxiliary_nontrivial_inertia_at_prime p k N hr hc P hp
    let y : K := ⟨zeta r,hR⟩
    have hy : y^(p^k) = 1 := by
      apply Subtype.ext
      exact (zeta_primitive r).pow_eq_one
    refine ⟨σ,hI,?_⟩
    change σ (y-y⁻¹) = -(y-y⁻¹)
    rw [map_sub,map_inv₀,hinv y hy,inv_inv]
    ring

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open ManuscriptFields NumberField AbsoluteGaloisQuotients
noncomputable section

/-- Lift actual partial cyclotomic conjugation to a single absolute
inertia element in Qbar. It fixes the mixed real auxiliary field,
negates the cyclotomic radical, and fixes every good integral quadratic
radical. This is the global algebraic-closure statement: transport to
the completed-local absolute Galois group is still required. -/
theorem quarter_auxiliary_absolute_cyclotomic_signs
    (p k N : ℕ) [Fact p.Prime] [NeZero (p^k)] [NeZero N]
    [NeZero (p^k*N)] (hr : 2 < p^k) (hc : (p^k).Coprime N)
    (Q : Ideal (RingOfIntegers Qbar)) [Q.IsPrime]
    (hp : (p : RingOfIntegers (full (p^k*N))) ∈
      Ideal.under (RingOfIntegers (full (p^k*N))) Q)
    (h2 : (2 : RingOfIntegers Qbar) ∉ Q) :
    ∃ f : AbsGal ℚ, f ∈ Ideal.inertia (AbsGal ℚ) Q ∧
      (∀ x : ↥(full N ⊔ real (p^k)), f (x : Qbar) = (x : Qbar)) ∧
      f (zeta (p^k) - (zeta (p^k))⁻¹) =
        -(zeta (p^k) - (zeta (p^k))⁻¹) ∧
      (∀ (n : ℕ) (b : RingOfIntegers Qbar),
        (n : RingOfIntegers Qbar) ∉ Q →
        b*b = n → RingOfIntegers.mapRingHom f.toRingHom b = b) := by
  classical
  let K := full (p^k*N)
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois ({p^k*N} : Set ℕ) ℚ K
  let j : FiniteNormal ℚ := ⟨K, inferInstance, inferInstance⟩
  let P : Ideal (RingOfIntegers K) := Ideal.under (RingOfIntegers K) Q
  letI : P.IsPrime := by dsimp [P]; infer_instance
  obtain ⟨σ,hfix,hinv,hreal,hI,_⟩ :=
    quarter_auxiliary_nontrivial_inertia_at_prime p k N hr hc P hp
  have hσ : σ ∈ Ideal.inertia (extension ℚ j ≃ₐ[ℚ] extension ℚ j)
      (Ideal.under (RingOfIntegers (extension ℚ j)) Q) :=
    Ideal.mem_inertia.mpr hI
  obtain ⟨f,hf,hres,hgood⟩ :=
    absolute_inertia_lift_fixes_good_square_roots ℚ Q h2 j σ hσ
  have hcomm (x : K) : f (x : Qbar) = (σ x : Qbar) := by
    have he : ((restriction ℚ j f) x : Qbar) = f (x : Qbar) :=
      f.restrictNormal_commutes (extension ℚ j) x
    rw [hres] at he
    exact he.symm
  have hzN : zeta N ∈ K :=
    primitive_divisor_mem N (p^k*N) ⟨p^k, Nat.mul_comm (p^k) N⟩
  have hzR : zeta (p^k) ∈ K :=
    primitive_divisor_mem (p^k) (p^k*N) ⟨N,rfl⟩
  let x : K := ⟨zeta N,hzN⟩
  let y : K := ⟨zeta (p^k),hzR⟩
  have hx : x^N = 1 := by
    apply Subtype.ext
    exact (zeta_primitive N).pow_eq_one
  have hy : y^(p^k) = 1 := by
    apply Subtype.ext
    exact (zeta_primitive (p^k)).pow_eq_one
  have hN : f (zeta N) = zeta N := by
    change f (x : Qbar) = (x : Qbar)
    rw [hcomm,hfix x hx]
  have hR : f (zeta (p^k)) = (zeta (p^k))⁻¹ := by
    change f (y : Qbar) = (y⁻¹ : K)
    rw [hcomm,hinv y hy]
  have hs : f (zeta (p^k) + (zeta (p^k))⁻¹) =
      zeta (p^k) + (zeta (p^k))⁻¹ := by
    rw [map_add,map_inv₀,hR,inv_inv,add_comm]
  refine ⟨f,hf,?_,?_,hgood⟩
  · let A := full N ⊔ real (p^k)
    let S : Set Qbar := {zeta N, zeta (p^k) + (zeta (p^k))⁻¹}
    have hAS : A = IntermediateField.adjoin ℚ S := by
      apply le_antisymm
      · apply sup_le
        · apply IntermediateField.adjoin_le_iff.mpr
          rintro x rfl
          exact IntermediateField.subset_adjoin ℚ S (by simp [S])
        · apply IntermediateField.adjoin_le_iff.mpr
          rintro x rfl
          exact IntermediateField.subset_adjoin ℚ S (by simp [S])
      · apply IntermediateField.adjoin_le_iff.mpr
        intro x hx
        simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact (le_sup_left : full N ≤ A)
            (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
        · exact (le_sup_right : real (p^k) ≤ A)
            (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have he : f.toAlgHom.comp (IntermediateField.adjoin ℚ S).val =
        (IntermediateField.adjoin ℚ S).val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro x hx
      simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hN
      · exact hs
    intro x
    let z : IntermediateField.adjoin ℚ S := ⟨x,hAS ▸ x.property⟩
    exact AlgHom.congr_fun he z
  · rw [map_sub,map_inv₀,hR,inv_inv]
    ring

end
end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

/-- The nonintegral-lower-parameter branch of MPVT Remark 4.4(b)
needs a prime splitting in the odd conductor but inert in the
quarter-point quadratic field. Dirichlet and quadratic reciprocity
give arbitrarily large primes with 3 a nonsquare modulo p.
This proves the residue-field condition, not yet the local-field
or automorphic comparison. -/
theorem quarter_auxiliary_inert_split_prime (N bound : ℕ)
    (hN : 0 < N) (hodd : N % 2 = 1) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ 5 < p ∧ ¬ p ∣ N ∧
      p ≡ 1 [MOD N] ∧ p % 12 = 7 ∧ ¬ IsSquare (3 : ZMod p) := by
  let a := 6*N+1
  have ha : a.Coprime (12*N) := by
    change Nat.gcd a (12*N) = 1
    let d := Nat.gcd a (12*N)
    have hda : d ∣ a := Nat.gcd_dvd_left _ _
    have hdb : d ∣ 12*N := Nat.gcd_dvd_right _ _
    have hda2 : d ∣ 2*a := dvd_mul_of_dvd_right hda 2
    have hd2 : d ∣ 2 := by
      have h := Nat.dvd_sub hda2 hdb
      convert h using 1 <;> dsimp [a] <;> omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd2 with hd | hd
    · exact hd
    · rw [hd] at hda
      have hh := Nat.dvd_iff_mod_eq_zero.mp hda
      dsimp [a] at hh
      omega
  obtain ⟨p,hgt,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (N+bound+5) (q := 12*N) (a := a) (by omega) ha
  have hn : ¬ p ∣ N := by
    intro h
    have := Nat.le_of_dvd hN h
    omega
  have hmodN : p ≡ 1 [MOD N] := by
    have h := Nat.ModEq.of_dvd (show N ∣ 12*N from ⟨12, by ring⟩) hmod
    apply h.trans
    change a % N = 1 % N
    dsimp [a]
    simp [Nat.add_mod, Nat.mul_mod]
  have h12 : p % 12 = 7 := by
    have h := Nat.ModEq.of_dvd (show 12 ∣ 12*N from ⟨N,rfl⟩) hmod
    change p % 12 = a % 12 at h
    dsimp [a] at h
    omega
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : p % 4 = 3 := by omega
  have hpne : p ≠ 3 := by omega
  have hcast : (p : ZMod 3) = 1 := by
    have hm : p ≡ 1 [MOD 3] := by
      change p % 3 = 1 % 3
      omega
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 3).2 hm
  have hs : IsSquare (p : ZMod 3) := by
    rw [hcast]
    exact ⟨1, by simp⟩
  refine ⟨p,hp,by omega,by omega,hn,hmodN,h12,?_⟩
  intro hsq
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := p) (q := 3) hp3 (by decide) hpne).mp hsq hs

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField

attribute [local instance] Ideal.Quotient.field in
/-- The actual mixed auxiliary cyclotomic field has residue degree one
at a split auxiliary prime. A square root of 3 would be integral
and would reduce to a square root in the prime field, contradicting
the inert-prime condition. This is the global field nonsquare
statement; the completion and the unramified extension still need
their own comparison. -/
theorem quarter_auxiliary_nonsquare_in_mixed_field
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal] :
    ¬ IsSquare (3 : K) := by
  classical
  let Q : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hf := (quarter_auxiliary_mixed_cyclotomic_ramification
    N p k hnd hcong K P).1
  have hd : Module.finrank (ℤ ⧸ Q) ((𝓞 K) ⧸ P) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal Q P]
    exact hf
  intro h
  obtain ⟨x,hx⟩ := h
  have hpow : x^2 = (3 : K) := by
    rw [pow_two]
    exact hx.symm
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (R := ℤ) (show 0 < (2 : ℕ) by decide)
    rw [hpow]
    simpa using (isIntegral_natCast (R := ℤ) (B := K) 3)
  let y : 𝓞 K := ⟨x,hi⟩
  have hy : y*y = (3 : 𝓞 K) := by
    apply Subtype.ext
    exact hx.symm
  let z := Ideal.Quotient.mk P y
  have hz : z*z = (3 : (𝓞 K) ⧸ P) := by
    dsimp [z]
    rw [← map_mul,hy]
    exact map_ofNat (Ideal.Quotient.mk P) 3
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (1 : (𝓞 K) ⧸ P) one_ne_zero).mp hd z
  have hc' : algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P) c = z := by
    simpa only [Algebra.smul_def,mul_one] using hc
  have hc2 : c*c = (3 : ℤ ⧸ Q) := by
    apply (algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P)).injective
    rw [map_mul,hc',hz]
    exact (map_ofNat (algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P)) 3).symm
  let e : (ℤ ⧸ Q) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  apply hn
  refine ⟨e c,?_⟩
  have h3 := congrArg e hc2
  simpa only [map_mul, map_ofNat] using h3.symm

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Filter WithZeroTopology
open scoped Topology algebraMap
attribute [local instance] Ideal.Quotient.field in
/-- Actual completed mixed cyclotomic field nonsquare obstruction.
Approximate a hypothetical root in the completion by a fraction integral
at the chosen prime. Reduce its numerator and denominator to the actual
degree-one global residue field, without assuming a completed residue
field identification. -/
theorem quarter_auxiliary_nonsquare_in_mixed_completion
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal] :
    ¬ IsSquare (3 : v.adicCompletion K) := by
  classical
  let C := v.adicCompletion K
  let w := v.valuation K
  let wc : Valuation C (WithZero (Multiplicative ℤ)) := Valued.v
  intro h
  obtain ⟨x,hx⟩ := h
  let g : C → C := fun z => z*z-3
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgc : g x = 0 := by dsimp [g]; rw [← hx,sub_self]
  have hwc : Continuous wc :=
    Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v)
  have ht : Tendsto (fun z : C => wc (g z)) (𝓝 x) (𝓝 0) := by
    have hh := (hwc.comp hg).continuousAt (x := x)
    change Tendsto (fun z : C => wc (g z)) (𝓝 x) (𝓝 (wc (g x))) at hh
    rwa [hgc,map_zero] at hh
  have hs : {z : C | wc (g z) < 1} ∈ 𝓝 x :=
    WithZeroTopology.tendsto_zero.mp ht 1 one_ne_zero
  obtain ⟨a,ha⟩ := (denseRange_algebraMap K v).mem_nhds hs
  change wc (g (algebraMap K C a)) < 1 at ha
  have hmap : algebraMap K C (a*a-3) = g (algebraMap K C a) := by
    simp only [g,map_sub,map_mul,map_ofNat]
  have herr : w (a*a-3) < 1 := by
    change v.valuation K (a*a-3) < 1
    rw [← valuedAdicCompletion_eq_valuation' v (a*a-3)]
    change wc (algebraMap K C (a*a-3)) < 1
    rw [hmap]
    exact ha
  have h3 : w (3 : K) ≤ 1 := by
    simpa only [w,map_ofNat] using (v.valuation_le_one (K := K) (3 : 𝓞 K))
  have hsq : w (a*a) ≤ 1 := by
    have h := w.map_add (a*a-3) 3
    rw [sub_add_cancel] at h
    exact h.trans (max_le (le_of_lt herr) h3)
  have haint : w a ≤ 1 := by
    by_contra! hh
    have hm : w a ≤ w a * w a := by
      calc
        w a = w a * 1 := by rw [mul_one]
        _ ≤ w a * w a := by gcongr
    rw [map_mul] at hsq
    exact (not_lt_of_ge (hm.trans hsq)) hh
  obtain ⟨n,d,hd⟩ := v.exists_primeCompl_mul_eq_of_integer a haint
  let P := v.asIdeal
  let Q : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  let r : 𝓞 K := n*n - 3*(d : 𝓞 K)*(d : 𝓞 K)
  have hrel : algebraMap (𝓞 K) K r =
      (a*a-3)*(algebraMap (𝓞 K) K (d : 𝓞 K) * algebraMap (𝓞 K) K (d : 𝓞 K)) := by
    simp only [r,map_sub,map_mul,map_ofNat, ← hd]
    ring
  have hdv : w (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
    change v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.property
  have hrv : w (algebraMap (𝓞 K) K r) < 1 := by
    simpa only [hrel,map_mul,hdv,mul_one] using herr
  have hr : r ∈ P := (v.valuation_lt_one_iff_mem (K := K) r).mp hrv
  let q : 𝓞 K →+* (𝓞 K) ⧸ P := Ideal.Quotient.mk P
  have hqr : q r = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hr
  have hdq : q (d : 𝓞 K) ≠ 0 := by
    intro h
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have heq : q n*q n = (3 : (𝓞 K) ⧸ P)*q (d : 𝓞 K)*q (d : 𝓞 K) := by
    apply sub_eq_zero.mp
    simpa only [r,map_sub,map_mul,map_ofNat] using hqr
  let z : (𝓞 K) ⧸ P := q n / q (d : 𝓞 K)
  have hz : z*z = (3 : (𝓞 K) ⧸ P) := by
    dsimp [z]
    rw [div_mul_div_comm]
    apply (div_eq_iff (mul_ne_zero hdq hdq)).2
    rw [heq,mul_assoc]
  have hf := (quarter_auxiliary_mixed_cyclotomic_ramification N p k hnd hcong K P).1
  have hdim : Module.finrank (ℤ ⧸ Q) ((𝓞 K) ⧸ P) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal Q P]
    exact hf
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : (𝓞 K) ⧸ P) one_ne_zero).mp hdim z
  have hc' : algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P) c = z := by
    simpa only [Algebra.smul_def,mul_one] using hc
  have hc2 : c*c = (3 : ℤ ⧸ Q) := by
    apply (algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P)).injective
    rw [map_mul,hc',hz]
    exact (map_ofNat (algebraMap (ℤ ⧸ Q) ((𝓞 K) ⧸ P)) 3).symm
  let e : (ℤ ⧸ Q) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  apply hn
  refine ⟨e c,?_⟩
  have h3 := congrArg e hc2
  simpa only [map_mul, map_ofNat] using h3.symm

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- The completed-field nonsquare obstruction gives an actual local
absolute Galois element negating every specified square root of 3.
This supplies the nontrivial specialization-character witness at
t = 1/4; identification of the MPVT base field remains separate. -/
theorem quarter_auxiliary_completion_quadratic_sign
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (b : AlgebraicClosure (v.adicCompletion K)) (hb : b*b = 3) :
    ∃ σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
      AlgebraicClosure (v.adicCompletion K), σ b = -b := by
  classical
  let F := v.adicCompletion K
  let E := AlgebraicClosure F
  -- The completion inherits characteristic zero from the number field.
  letI : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  letI : IsGalois F E := IsAlgClosure.isGalois F E
  have hns : ¬ IsSquare (3 : F) :=
    quarter_auxiliary_nonsquare_in_mixed_completion N p k hnd hcong hn K v
  have hnr : b ∉ Set.range (algebraMap F E) := by
    rintro ⟨a,ha⟩
    apply hns
    refine ⟨a,?_⟩
    apply (algebraMap F E).injective
    rw [map_mul,ha,hb,map_ofNat]
  have hnf : ∃ σ : E ≃ₐ[F] E, σ b ≠ b := by
    by_contra! hh
    exact hnr ((InfiniteGalois.mem_range_algebraMap_iff_fixed b).2 hh)
  obtain ⟨σ,hσ⟩ := hnf
  have hs : σ b * σ b = b*b := by
    calc
      _ = σ (b*b) := (map_mul σ b b).symm
      _ = σ 3 := congrArg (fun x : E => σ x) hb
      _ = 3 := map_ofNat σ 3
      _ = _ := hb.symm
  have hp : (σ b-b)*(σ b+b) = 0 := by
    calc
      _ = σ b * σ b - b*b := by ring
      _ = 0 := sub_eq_zero.mpr hs
  refine ⟨σ,?_⟩
  rcases mul_eq_zero.mp hp with he | he
  · exact (hσ (sub_eq_zero.mp he)).elim
  · exact eq_neg_of_add_eq_zero_left he

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- Simultaneous radical witness for the lower quarter-point product
character in MPVT Theorem 4.3: fix all auxiliary roots of unity and
negate the specified square root of 1-1/4 in the full mixed completion.
The embedding of the motive field and external local-type application
remain separate. -/
theorem quarter_auxiliary_lower_product_character_witness
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (b : AlgebraicClosure (v.adicCompletion K))
    (hb : b*b = 1 - (1 : AlgebraicClosure (v.adicCompletion K))/4) :
    ∃ σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
      AlgebraicClosure (v.adicCompletion K),
      (∀ z : AlgebraicClosure (v.adicCompletion K),
        z^(p^(k+1)) = 1 → σ z = z) ∧ σ b = -b := by
  classical
  let F := v.adicCompletion K
  let E := AlgebraicClosure F
  letI : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  letI : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  have hp : p.Prime := Fact.out
  have hN : N ≠ 0 := by
    intro h
    subst N
    exact hnd (dvd_zero p)
  have hnpos : 0 < p^(k+1)*N :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hN)
  obtain ⟨u,hu⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (A := ℚ) (B := K) (S := {p^(k+1)*N}) (Set.mem_singleton _) hnpos.ne'
  have hu' : IsPrimitiveRoot (u^N) (p^(k+1)) :=
    hu.pow hnpos (Nat.mul_comm _ _)
  let j : K →+* E := (algebraMap F E).comp (algebraMap K F)
  have hj : IsPrimitiveRoot (j (u^N)) (p^(k+1)) :=
    hu'.map_of_injective j.injective
  have hb' : (2*b)*(2*b) = (3 : E) := by
    change b*b = 1 - (1 : E)/4 at hb
    calc
      _ = 4*(b*b) := by ring
      _ = 3 := by rw [hb]; norm_num
  obtain ⟨σ,hσ⟩ := quarter_auxiliary_completion_quadratic_sign
    N p k hnd hcong hn K v (2*b) hb'
  refine ⟨σ,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,hi⟩ := hj.eq_pow_of_pow_eq_one hz
    rw [← hi,map_pow]
    have hfix : σ (j (u^N)) = j (u^N) :=
      σ.commutes (algebraMap K F (u^N))
    rw [hfix]
  · have h : (2 : E)*σ b = -(2*b) := by
      simpa only [map_mul,map_ofNat] using hσ
    linear_combination h / 2

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The actual quadratic radical extension of the mixed completion
has degree exactly two. The minimal polynomial is identified, not
merely a polynomial that annihilates the radical. Unramifiedness and
the comparison with the smaller motive-field completion remain open. -/
theorem quarter_auxiliary_completion_quadratic_degree
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (b : AlgebraicClosure (v.adicCompletion K)) (hb : b*b = 3) :
    let F := v.adicCompletion K
    minpoly F b = (X^2 - C (3 : F)) ∧
      Module.finrank F (IntermediateField.adjoin F ({b} : Set (AlgebraicClosure F))) = 2 := by
  classical
  let F := v.adicCompletion K
  let E := AlgebraicClosure F
  letI : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  letI : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  have hns : ¬ IsSquare (3 : F) :=
    quarter_auxiliary_nonsquare_in_mixed_completion N p k hnd hcong hn K v
  let f : F[X] := X^2 - C 3
  have hd : f.natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) (3 : F)
  have hm : f.Monic :=
    Polynomial.monic_X_pow_sub_C (3 : F) (n := 2) (by decide)
  have hir : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]
      decide
    · intro x hx
      apply hns
      refine ⟨x, ?_⟩
      change f.eval x = 0 at hx
      have h : x^2 - 3 = 0 := by simpa [f] using hx
      exact (sub_eq_zero.mp h).symm.trans (pow_two x)
  have he : aeval b f = 0 := by
    simp [f, pow_two, hb, map_ofNat]
  have hmin : f = minpoly F b :=
    minpoly.eq_of_irreducible_of_monic hir he hm
  have hint : IsIntegral F b := ⟨f,hm,he⟩
  change minpoly F b = f ∧ Module.finrank F (IntermediateField.adjoin F {b}) = 2
  refine ⟨hmin.symm, ?_⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin, hd]

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField

attribute [local instance] Ideal.Quotient.field in
/-- Residue degree of the actual quadratic radical extension at a split
auxiliary prime. For any quadratic number field extension of the mixed
cyclotomic field containing a square root of 3, every prime above the
chosen prime has residue degree two. This establishes the residue part
of unramifiedness; the global-to-completion comparison remains separate. -/
theorem quarter_auxiliary_global_radical_residue_degree
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (hP0 : P ≠ ⊥) (hdegree : Module.finrank K L = 2)
    (b : L) (hb : b*b = 3) :
    Q.inertiaDeg (𝓞 K) = 2 := by
  classical
  let R : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hf := (quarter_auxiliary_mixed_cyclotomic_ramification
    N p k hnd hcong K P).1
  have ht := Ideal.inertiaDeg_tower (R := ℤ) P Q
  rw [hf, one_mul] at ht
  have hn1 : Q.inertiaDeg ℤ ≠ 1 := by
    intro h
    have hd : Module.finrank (ℤ ⧸ R) ((𝓞 L) ⧸ Q) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal R Q]
      exact h
    have hi : IsIntegral ℤ b := by
      apply IsIntegral.of_pow (R := ℤ) (show 0 < (2 : ℕ) by decide)
      rw [pow_two,hb]
      simpa using (isIntegral_natCast (R := ℤ) (B := L) 3)
    let y : 𝓞 L := ⟨b,hi⟩
    have hy : y*y = (3 : 𝓞 L) := by
      apply Subtype.ext
      exact hb
    let z := Ideal.Quotient.mk Q y
    have hz : z*z = (3 : (𝓞 L) ⧸ Q) := by
      dsimp [z]
      rw [← map_mul,hy]
      exact map_ofNat (Ideal.Quotient.mk Q) 3
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero'
      (1 : (𝓞 L) ⧸ Q) one_ne_zero).mp hd z
    have hc' : algebraMap (ℤ ⧸ R) ((𝓞 L) ⧸ Q) c = z := by
      simpa only [Algebra.smul_def,mul_one] using hc
    have hc2 : c*c = (3 : ℤ ⧸ R) := by
      apply (algebraMap (ℤ ⧸ R) ((𝓞 L) ⧸ Q)).injective
      rw [map_mul,hc',hz]
      exact (map_ofNat (algebraMap (ℤ ⧸ R) ((𝓞 L) ⧸ Q)) 3).symm
    let e : (ℤ ⧸ R) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    apply hn
    refine ⟨e c,?_⟩
    have h3 := congrArg e hc2
    simpa only [map_mul,map_ofNat] using h3.symm
  have hpos : 0 < Q.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos Q (𝓞 K)
  have hle : Q.inertiaDeg (𝓞 K) ≤ 2 := by
    rw [← hdegree]
    rw [← Ideal.inertiaDeg'_eq_inertiaDeg P Q]
    letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := by
      constructor
      intro c x hcx
      rw [Algebra.smul_def] at hcx
      rcases mul_eq_zero.mp hcx with hc | hx
      · left
        exact (NumberField.RingOfIntegers.algebraMap.injective K L)
          (hc.trans (map_zero (algebraMap (𝓞 K) (𝓞 L))).symm)
      · exact Or.inr hx
    exact Ideal.inertiaDeg_le_finrank (𝓞 L) K L Q hP0
  omega

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField

/-- The quadratic radical extension is unramified at the auxiliary prime:
its actual relative residue degree is two and its ramification index is one.
The extension and prime are supplied as in the verified residue-degree theorem.
Identification of its completion with the local radical field is separate. -/
theorem quarter_auxiliary_global_radical_unramified
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (hP0 : P ≠ ⊥) (hdegree : Module.finrank K L = 2)
    (b : L) (hb : b*b = 3) :
    P.ramificationIdx' Q = 1 ∧ Q.inertiaDeg (𝓞 K) = 2 := by
  classical
  have hf := quarter_auxiliary_global_radical_residue_degree
    N p k hnd hcong hn K L P Q hP0 hdegree b hb
  have hQ : Q ∈ IsDedekindDomain.primesOverFinset P (𝓞 L) :=
    (IsDedekindDomain.mem_primesOverFinset_iff hP0 _).mpr
      ⟨inferInstance, inferInstance⟩
  have he : 0 < P.ramificationIdx' Q :=
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q hP0)
  have hbound : P.ramificationIdx' Q * P.inertiaDeg' Q ≤ Module.finrank K L := by
    rw [← Ideal.sum_ramification_inertia (𝓞 L) K L hP0,
        ← Finset.add_sum_erase _ _ hQ]
    exact Nat.le_add_right _ _
  rw [Ideal.inertiaDeg'_eq_inertiaDeg P Q, hf, hdegree] at hbound
  exact ⟨by omega, hf⟩

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField Polynomial

/- Construct the actual global quadratic number field inside the algebraic
closure of the mixed cyclotomic field. The degree and root are derived from
the auxiliary residue obstruction rather than supplied as hypotheses.
This supplies the field input for the radical ramification theorem. -/
set_option maxHeartbeats 6000000 in
theorem quarter_auxiliary_global_radical_field
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal] :
    ∃ b : AlgebraicClosure K, b*b = 3 ∧
      minpoly K b = (X^2 - C (3 : K)) ∧
      Module.finrank K (IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))) = 2 ∧
      NumberField (IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))) := by
  classical
  obtain ⟨b,hbpow⟩ := IsAlgClosed.exists_pow_nat_eq
    (3 : AlgebraicClosure K) (n := 2) (by decide)
  have hb : b*b = 3 := by simpa only [pow_two] using hbpow
  have hns : ¬ IsSquare (3 : K) :=
    quarter_auxiliary_nonsquare_in_mixed_field N p k hnd hcong hn K P
  let f : K[X] := X^2 - C 3
  have hd : f.natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) (3 : K)
  have hm : f.Monic :=
    Polynomial.monic_X_pow_sub_C (3 : K) (n := 2) (by decide)
  have hir : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]
      decide
    · intro x hx
      apply hns
      refine ⟨x, ?_⟩
      change f.eval x = 0 at hx
      have h : x^2 - 3 = 0 := by simpa [f] using hx
      exact (sub_eq_zero.mp h).symm.trans (pow_two x)
  have he : aeval b f = 0 := by
    simp [f, pow_two, hb, map_ofNat]
  have hmin : f = minpoly K b :=
    minpoly.eq_of_irreducible_of_monic hir he hm
  have hint : IsIntegral K b := ⟨f,hm,he⟩
  letI : FiniteDimensional K (IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine ⟨b,hb,hmin.symm,?_,?_⟩
  · rw [IntermediateField.adjoin.finrank hint, ← hmin, hd]
  · exact NumberField.of_module_finite K _

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField

/-- The auxiliary prime has exactly one prime above it in the quadratic
radical extension. Every term in the fundamental ramification identity
is exactly two, so the entire prime fibre has cardinality one. This also
proves existence without assuming a prime of the extension as input. -/
theorem quarter_auxiliary_global_radical_unique_prime
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (hP0 : P ≠ ⊥) (hdegree : Module.finrank K L = 2)
    (b : L) (hb : b*b = 3) :
    (IsDedekindDomain.primesOverFinset P (𝓞 L)).card = 1 := by
  classical
  let s := IsDedekindDomain.primesOverFinset P (𝓞 L)
  have hterm (Q : Ideal (𝓞 L)) (hQ : Q ∈ s) :
      P.ramificationIdx' Q * P.inertiaDeg' Q = 2 := by
    have h := (IsDedekindDomain.mem_primesOverFinset_iff hP0 (𝓞 L)).mp hQ
    letI : Q.IsPrime := by
      first | exact h.1 | exact h.1.isPrime
    letI : Q.LiesOver P := h.2
    letI : Q.IsMaximal := by
      apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := 𝓞 K) Q
      rw [← (show Q.LiesOver P from inferInstance).over]
      infer_instance
    letI : Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
      Ideal.LiesOver.trans Q P _
    obtain ⟨he,hf⟩ := quarter_auxiliary_global_radical_unramified
      N p k hnd hcong hn K L P Q hP0 hdegree b hb
    rw [Ideal.inertiaDeg'_eq_inertiaDeg P Q, he, hf, one_mul]
  have hs : (∑ Q ∈ s, P.ramificationIdx' Q * P.inertiaDeg' Q) = 2 := by
    rw [show s = IsDedekindDomain.primesOverFinset P (𝓞 L) from rfl,
      Ideal.sum_ramification_inertia (𝓞 L) K L hP0, hdegree]
  have hc : (∑ Q ∈ s, P.ramificationIdx' Q * P.inertiaDeg' Q) =
      ∑ _Q ∈ s, (2 : ℕ) := Finset.sum_congr rfl hterm
  have hsum : (∑ _Q ∈ s, (2 : ℕ)) = s.card * 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul] <;> rfl
  have hcard : s.card * 2 = 2 := hsum.symm.trans (hc.symm.trans hs)
  change s.card = 1
  omega

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField Polynomial

-- Construct the global radical field and its actual unique prime together.
-- No quadratic extension or prime upstairs is supplied.
set_option maxHeartbeats 6000000 in
theorem quarter_auxiliary_constructed_radical_prime
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (hP0 : P ≠ ⊥) :
    ∃ b : AlgebraicClosure K, b*b = 3 ∧
      minpoly K b = (X^2 - C (3 : K)) ∧
      let L := IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))
      ∃ hL : NumberField L,
        letI := hL
        Module.finrank K L = 2 ∧
        ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver P ∧
          P.ramificationIdx' Q = 1 ∧ P.inertiaDeg' Q = 2 ∧
          ∀ Q' : Ideal (𝓞 L),
            Q' ∈ IsDedekindDomain.primesOverFinset P (𝓞 L) → Q' = Q := by
  classical
  obtain ⟨b,hb,hmin,hdegree,hL⟩ := quarter_auxiliary_global_radical_field
    N p k hnd hcong hn K P
  let L := IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))
  letI : NumberField L := hL
  let bL : L := ⟨b, IntermediateField.subset_adjoin K _ (Set.mem_singleton b)⟩
  have hbL : bL*bL = 3 := by
    apply Subtype.ext
    change b*b = 3
    exact hb
  have hcard := quarter_auxiliary_global_radical_unique_prime
    N p k hnd hcong hn K L P hP0 hdegree bL hbL
  obtain ⟨Q,hQset⟩ := Finset.card_eq_one.mp hcard
  have hQ : Q ∈ IsDedekindDomain.primesOverFinset P (𝓞 L) := by
    rw [hQset]
    simp
  have h := (IsDedekindDomain.mem_primesOverFinset_iff hP0 (𝓞 L)).mp hQ
  letI : Q.IsPrime := by
    first | exact h.1 | exact h.1.isPrime
  letI : Q.LiesOver P := h.2
  letI : Q.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := 𝓞 K) Q
    rw [← (show Q.LiesOver P from inferInstance).over]
    infer_instance
  letI : Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Ideal.LiesOver.trans Q P _
  obtain ⟨he,hf⟩ := quarter_auxiliary_global_radical_unramified
    N p k hnd hcong hn K L P Q hP0 hdegree bL hbL
  have hf' : P.inertiaDeg' Q = 2 :=
    (Ideal.inertiaDeg'_eq_inertiaDeg P Q).trans hf
  refine ⟨b,hb,hmin,hL,hdegree,Q,inferInstance,inferInstance,he,hf',?_⟩
  intro Q' hQ'
  rw [hQset] at hQ'
  exact Finset.mem_singleton.mp hQ'

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial

-- Embed the actual global radical into the algebraic closure of the
-- chosen completion. The embedding extends the canonical map K -> K_v.
-- This is the algebraic part of global-to-local comparison, not yet an
-- isomorphism of valued completions of the number fields.
set_option maxHeartbeats 6000000 in
theorem quarter_auxiliary_radical_local_embedding
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (b : AlgebraicClosure K) (hb : b*b = 3) :
    let F := v.adicCompletion K
    ∃ j : AlgebraicClosure K →+* AlgebraicClosure F,
      (∀ x : K, j (algebraMap K (AlgebraicClosure K) x) =
        algebraMap F (AlgebraicClosure F) (algebraMap K F x)) ∧
      j b * j b = 3 ∧
      minpoly F (j b) = (X^2 - C (3 : F)) ∧
      Module.finrank F (IntermediateField.adjoin F
        ({j b} : Set (AlgebraicClosure F))) = 2 := by
  classical
  let F := v.adicCompletion K
  let E := AlgebraicClosure F
  let g : K →+* E := (algebraMap F E).comp (algebraMap K F)
  letI : Algebra K E := g.toAlgebra
  let j : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have hj (x : K) : j (algebraMap K (AlgebraicClosure K) x) =
      algebraMap F E (algebraMap K F x) := by
    change j (algebraMap K (AlgebraicClosure K) x) = g x
    exact j.commutes x
  have hroot : j b * j b = (3 : E) := by
    rw [← map_mul, hb, map_ofNat]
  obtain ⟨hm,hd⟩ := quarter_auxiliary_completion_quadratic_degree
    N p k hnd hcong hn K v (j b) hroot
  exact ⟨j.toRingHom,hj,hroot,hm,hd⟩

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped TensorProduct

/- Actual scalar extension of the global quadratic radical field to the
chosen completion. Since the local minimal polynomial is still quadratic,
the tensor product is identified with the local radical field, not a split
algebra. The topology and identification with the upstairs adic completion
are separate obligations. -/
set_option maxHeartbeats 6000000 in
theorem quarter_auxiliary_radical_scalar_extension
    (N p k : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ N)
    (hcong : p ≡ 1 [MOD N]) (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(k+1)*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal] :
    let F := v.adicCompletion K
    ∃ (b : AlgebraicClosure K) (j : AlgebraicClosure K →+* AlgebraicClosure F),
      b*b = 3 ∧
      (∀ x : K, j (algebraMap K (AlgebraicClosure K) x) =
        algebraMap F (AlgebraicClosure F) (algebraMap K F x)) ∧
      ∃ e : (F ⊗[K] ↥(IntermediateField.adjoin K ({b} : Set (AlgebraicClosure K)))) ≃ₐ[F]
          ↥(IntermediateField.adjoin F ({j b} : Set (AlgebraicClosure F))),
        e (1 ⊗ₜ[K] IntermediateField.AdjoinSimple.gen K b) =
          IntermediateField.AdjoinSimple.gen F (j b) := by
  classical
  let F := v.adicCompletion K
  obtain ⟨b,hb,hm,_,_⟩ :=
    quarter_auxiliary_global_radical_field N p k hnd hcong hn K v.asIdeal
  obtain ⟨j,hj,hroot,hmF,_⟩ :=
    quarter_auxiliary_radical_local_embedding N p k hnd hcong hn K v b hb
  have hi : IsIntegral K b := by
    refine ⟨X^2 - C (3 : K),
      Polynomial.monic_X_pow_sub_C (3 : K) (n := 2) (by decide), ?_⟩
    simp [pow_two, hb, map_ofNat]
  have hiF : IsIntegral F (j b) := by
    refine ⟨X^2 - C (3 : F),
      Polynomial.monic_X_pow_sub_C (3 : F) (n := 2) (by decide), ?_⟩
    simp [pow_two, hroot, map_ofNat]
  let g := IntermediateField.adjoinRootEquivAdjoin K hi
  let gF := IntermediateField.adjoinRootEquivAdjoin F hiF
  let T := F ⊗[K] K
  let u : T ≃ₐ[F] F := Algebra.TensorProduct.rid K F F
  let q : T[X] := Polynomial.map
    (Algebra.TensorProduct.includeRight : K →ₐ[K] T).toRingHom (minpoly K b)
  have hq : Polynomial.map u.toRingEquiv.toRingHom q = minpoly F (j b) := by
    rw [hmF]
    simp [q, hm, map_ofNat]
  let e1 := Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) g.symm
  let e2 := AdjoinRoot.tensorAlgEquiv (R := K) (T := F) (minpoly K b) q rfl
  let e3 := AdjoinRoot.mapAlgEquiv u q (minpoly F (j b))
    (by
      change Associated (Polynomial.map u.toRingEquiv.toRingHom q) (minpoly F (j b))
      rw [hq] <;> exact Associated.refl _)
  let e := ((e1.trans e2).trans e3).trans gF
  refine ⟨b,j,hb,hj,e,?_⟩
  have hg : g.symm (IntermediateField.AdjoinSimple.gen K b) =
      AdjoinRoot.root (minpoly K b) := by
    apply g.injective
    simp [g]
  change gF (e3 (e2 (e1 (1 ⊗ₜ[K] IntermediateField.AdjoinSimple.gen K b)))) = _
  simp [e1, e2, e3, hg, gF, IntermediateField.adjoinRootEquivAdjoin_apply_root] <;> rfl

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial

-- Use the positive exponent of the MPVT local-type theorem itself.
-- The lower quarter-point sign witness fixes every root of unity of order
-- dividing the entire mixed conductor, including those needed for a
-- residual cyclotomic enlargement. Motive-field identification and
-- the application of the external local-type theorem remain separate.
set_option maxHeartbeats 6000000 in
theorem quarter_auxiliary_lower_full_conductor_witness
    (N p e : ℕ) [Fact p.Prime] (he : 0 < e)
    (hnd : ¬ p ∣ N) (hcong : p ≡ 1 [MOD N])
    (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^e*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (b : AlgebraicClosure (v.adicCompletion K))
    (hb : b*b = 1 - (1 : AlgebraicClosure (v.adicCompletion K))/4) :
    ∃ σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
      AlgebraicClosure (v.adicCompletion K),
      (∀ (d : ℕ), d ∣ p^e*N →
        ∀ z : AlgebraicClosure (v.adicCompletion K), z^d = 1 → σ z = z) ∧
      σ b = -b ∧ σ b ≠ b := by
  classical
  let F := v.adicCompletion K
  let E := AlgebraicClosure F
  letI : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  letI : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  have hp : p.Prime := Fact.out
  have hN : N ≠ 0 := by
    intro h
    subst N
    exact hnd (dvd_zero p)
  have hnpos : 0 < p^e*N :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hN)
  letI : NeZero (p^e*N) := ⟨hnpos.ne'⟩
  have hexp : (e-1)+1 = e := Nat.sub_add_cancel (by omega : 1 ≤ e)
  letI : IsCyclotomicExtension {p^((e-1)+1)*N} ℚ K := by
    rw [hexp]
    infer_instance
  obtain ⟨σ,_,hs⟩ := quarter_auxiliary_lower_product_character_witness
    N p (e-1) hnd hcong hn K v b hb
  obtain ⟨u,hu⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (A := ℚ) (B := K) (S := {p^e*N}) (Set.mem_singleton _) hnpos.ne'
  let j : K →+* E := (algebraMap F E).comp (algebraMap K F)
  have hj : IsPrimitiveRoot (j u) (p^e*N) := hu.map_of_injective j.injective
  refine ⟨σ,?_,hs,?_⟩
  · intro d hd z hz
    obtain ⟨m,hm⟩ := hd
    have hz' : z^(p^e*N) = 1 := by rw [hm,pow_mul,hz,one_pow]
    obtain ⟨i,_,hi⟩ := @IsPrimitiveRoot.eq_pow_of_pow_eq_one E _ _
      (p^e*N) ⟨hnpos.ne'⟩ (j u) z hj hz'
    rw [← hi,map_pow]
    have hfix : σ (j u) = j u := σ.commutes (algebraMap K F u)
    rw [hfix]
  · intro hf
    have hzero : b = 0 := by
      have h : b = -b := hf.symm.trans hs
      linear_combination h / 2
    rw [hzero] at hb
    norm_num at hb

end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial

private theorem restrict_over_fixed_generators
    {M F E : Type*} [Field M] [Field F] [Field E]
    [Algebra M F] [Algebra F E] [Algebra M E]
    (tower : IsScalarTower M F E) (σ : E ≃ₐ[F] E)
    (S : Set E) (h : ∀ z ∈ S, σ z = z) :
    ∃ η : E ≃ₐ[IntermediateField.adjoin M S] E, ∀ z, η z = σ z := by
  letI : IsScalarTower M F E := tower
  let τ : E ≃ₐ[M] E := σ.restrictScalars M
  let L := IntermediateField.adjoin M S
  have hτ : τ ∈ L.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff L τ).mpr
    exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff M (S := S) τ).mpr h
  refine ⟨L.fixingSubgroupEquiv ⟨τ,hτ⟩,fun z => ?_⟩
  exact congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply L ⟨τ,hτ⟩) z

set_option maxHeartbeats 6000000 in
/-- The lower quarter-point witness survives adjoining the d-th roots
of unity to a compatible intermediate base M when d divides the full
conductor. The motive field and completion embeddings remain separate
obligations. -/
theorem quarter_auxiliary_lower_cyclotomic_enlargement
    (N p e : ℕ) [Fact p.Prime] (he : 0 < e)
    (hnd : ¬ p ∣ N) (hcong : p ≡ 1 [MOD N])
    (hn : ¬ IsSquare (3 : ZMod p))
    (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p^e*N} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal]
    [v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal]
    (M : Type*) [Field M] [base : Algebra M (v.adicCompletion K)]
    [extAlg : Algebra M (AlgebraicClosure (v.adicCompletion K))]
    -- The tower must use the chosen M-algebra on the closure. Its
    -- default scalar action comes from the completion instead.
    [tower : @IsScalarTower M (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
      base.toSMul (AlgebraicClosure.instAlgebra (v.adicCompletion K)
        (R := v.adicCompletion K)).toSMul extAlg.toSMul]
    (d : ℕ) (hd : d ∣ p^e*N)
    (b : AlgebraicClosure (v.adicCompletion K))
    (hb : b*b = 1 - (1 : AlgebraicClosure (v.adicCompletion K))/4) :
    let E := AlgebraicClosure (v.adicCompletion K)
    let L := IntermediateField.adjoin M {z : E | z^d = 1}
    ∃ η : E ≃ₐ[L] E,
      (∀ (r : ℕ), r ∣ p^e*N → ∀ z : E, z^r = 1 → η z = z) ∧
      η b = -b ∧ η b ≠ b := by
  classical
  dsimp only
  let E := AlgebraicClosure (v.adicCompletion K)
  obtain ⟨σ,hroots,hs,hne⟩ :=
    quarter_auxiliary_lower_full_conductor_witness N p e he hnd hcong hn K v b hb
  obtain ⟨η,hη⟩ := restrict_over_fixed_generators (M := M) tower σ
    {z : E | z^d = 1} (fun z hz => hroots d hd z hz)
  exact ⟨η,fun r hr z hz => (hη z).trans (hroots r hr z hz),
    (hη b).trans hs,fun h => hne ((hη b).symm.trans h)⟩

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity

-- MPVT (arXiv:2612.18507v1, Table 3.1 and proof of Theorem A):
-- the rational terminal curve is y^2 + xy + (t/27)y = x^3.
-- At the two quarter points the coefficients t/27 are 1/108 and 1/36.
-- These are actual affine point counts at good primes 5 and 7.
-- This finite calculation is not the projective point-count theorem,
-- the non-CM specialization theorem, or the automorphic attachment.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem quarter_seed_affine_counts :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      (fun z => 108 * (z.2^2 + z.1*z.2 - z.1^3) + z.2 = 0)).card = 2 ∧
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun z => 108 * (z.2^2 + z.1*z.2 - z.1^3) + z.2 = 0)).card = 8 ∧
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      (fun z => 36 * (z.2^2 + z.1*z.2 - z.1^3) + z.2 = 0)).card = 8 ∧
    ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun z => 36 * (z.2^2 + z.1*z.2 - z.1^3) + z.2 = 0)).card = 8 := by
  decide

end PaperIII.RevisedModularity

namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- Realize the quarter-point valuation numerator in the localization of
the actual ring of integers at a nonzero maximal ideal. Its exponent is
the cardinality of the actual number-field residue quotient minus one,
not the cardinality of an unrelated finite field. The hypothesis on the
lower root is supplied by the appropriate quadratic number field; the
auxiliary prime and field compatibility are separate obligations. -/
theorem quarter_number_field_prime_valuation
    {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥)
    (e : K →+* ℝ) (t : ℝ)
    (ht : (t = 1/4 ∧ ∃ s : 𝓞 K, s^2 = 3) ∨
      (t = 3/4 ∧ (3 : 𝓞 K) ∉ P)) :
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP⟩
    let R := ↥(v.valuationSubringAtPrime K)
    letI : IsLocalization P.primeCompl R :=
      IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        (R := 𝓞 K) (K := K) v
    letI : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP R
    ∃ a b : R, a*b = 1 ∧ e (a : K) + e (b : K) = 2-4/t ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 K) ⧸ P)-1)-1) ≠ 0 ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 K) ⧸ P)-1)-1) ≠ ⊤ := by
  classical
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP⟩
  let R := ↥(v.valuationSubringAtPrime K)
  letI : IsLocalization P.primeCompl R :=
    IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        (R := 𝓞 K) (K := K) v
  letI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP R
  letI : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  let q : ((𝓞 K) ⧸ P) ≃ IsLocalRing.ResidueField R :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P R).toEquiv
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofEquiv _ q
  have hcard : Fintype.card (IsLocalRing.ResidueField R) =
      Nat.card ((𝓞 K) ⧸ P) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr q).symm
  let er : R →+* ℝ := e.comp (v.valuationSubringAtPrime K).toSubring.subtype
  have htR : (t = 1/4 ∧ ∃ s : R, s^2 = 3) ∨
      (t = 3/4 ∧ IsUnit (3:R)) := by
    rcases ht with ⟨ht,⟨s,hs⟩⟩ | ⟨ht,h3⟩
    · left
      refine ⟨ht,algebraMap (𝓞 K) R s,?_⟩
      rw [← map_pow, hs, map_ofNat]
    · right
      refine ⟨ht,?_⟩
      have hu := IsLocalization.map_units R
        (⟨(3 : 𝓞 K),h3⟩ : P.primeCompl)
      simpa only [map_ofNat] using hu
  obtain ⟨a,b,hab,hs,hv0,hvt⟩ := quarter_dvr_root_construction er t htR
  rw [hcard] at hv0 hvt
  exact ⟨a,b,hab,hs,hv0,hvt⟩

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField Polynomial
noncomputable section

/-- MPVT (arXiv:2612.18507v1, equation (4)): construct the exact real
root field at the lower quarter point, not an arbitrary field containing
a square root of 3. The integral element is twice the actual root
generator. This discharges the lower root-field input of
quarter_number_field_prime_valuation. Auxiliary-prime compatibility,
local characters and motive comparison remain separate. -/
theorem quarter_lower_exact_root_field :
    let L := IntermediateField.adjoin ℚ
      ({Real.sqrt (1-(1:ℝ)/4)} : Set ℝ)
    NumberField L ∧ ∃ z : 𝓞 L, z^2 = 3 := by
  let s : ℝ := Real.sqrt (1-(1:ℝ)/4)
  let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
  change NumberField L ∧ ∃ z : 𝓞 L, z^2 = 3
  have hs : s^2 = (3:ℝ)/4 := by
    change Real.sqrt (1-(1:ℝ)/4)^2 = (3:ℝ)/4
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 1-(1:ℝ)/4)]
    norm_num
  have hi : IsIntegral ℚ s := by
    refine ⟨X^2 - C ((3:ℚ)/4),
      Polynomial.monic_X_pow_sub_C ((3:ℚ)/4) (n := 2) (by decide), ?_⟩
    simp [hs] <;> norm_num
  letI : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField L := NumberField.of_module_finite ℚ L
  let x : L := ⟨s, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton s)⟩
  have hx : (2*x)^2 = (3:L) := by
    apply Subtype.ext
    change (2*s)^2 = (3:ℝ)
    nlinarith [hs]
  have hz : IsIntegral ℤ (2*x) := by
    refine ⟨X^2 - C (3:ℤ),
      Polynomial.monic_X_pow_sub_C (3:ℤ) (n := 2) (by decide), ?_⟩
    simp [hx]
  let z : 𝓞 L := ⟨2*x,hz⟩
  refine ⟨inferInstance,z,?_⟩
  apply RingOfIntegers.coe_injective
  change (2*x)^2 = (3:L)
  exact hx

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- Specialize the audited number-field valuation to the actual MPVT
lower quarter-point field. Identify the reciprocal roots in its real
embedding; no arbitrary ambient number field or square-root hypothesis
is needed. Identification with the selected auxiliary rational prime
and the motive-field local characters remains separate. -/
theorem quarter_lower_exact_prime_valuation :
    let s := Real.sqrt (1-(1:ℝ)/4)
    let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
    letI : NumberField L := quarter_lower_exact_root_field.1
    ∀ (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : P ≠ ⊥),
    let v : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, hP⟩
    let R := ↥(v.valuationSubringAtPrime L)
    letI : IsLocalization P.primeCompl R :=
      IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        (R := 𝓞 L) (K := L) v
    letI : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hP R
    ∃ a b : R, a*b = 1 ∧
      ((((a : L) : ℝ) = -7-8*s) ∨ (((a : L) : ℝ) = -7+8*s)) ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 L) ⧸ P)-1)-1) ≠ 0 ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 L) ⧸ P)-1)-1) ≠ ⊤ := by
  classical
  dsimp only
  let s := Real.sqrt (1-(1:ℝ)/4)
  let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
  letI : NumberField L := quarter_lower_exact_root_field.1
  intro P hmax hP
  let v : HeightOneSpectrum (𝓞 L) := ⟨P, hmax.isPrime, hP⟩
  let R := ↥(v.valuationSubringAtPrime L)
  letI : IsLocalization P.primeCompl R :=
    IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
      (R := 𝓞 L) (K := L) v
  letI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hP R
  have hz : ∃ z : 𝓞 L, z^2 = 3 := quarter_lower_exact_root_field.2
  obtain ⟨a,b,hab,hs,hv0,hvt⟩ :=
    quarter_number_field_prime_valuation P hP L.val.toRingHom (1/4)
      (Or.inl ⟨rfl,hz⟩)
  let A : ℝ := ((a : L) : ℝ)
  let B : ℝ := ((b : L) : ℝ)
  have hsum : A+B = -14 := by
    change A+B = 2-4/(1/4:ℝ) at hs
    norm_num at hs
    exact hs
  have hprod : A*B = 1 := by
    have hh := congrArg (fun x : R => ((x : L) : ℝ)) hab
    change A*B = 1 at hh
    exact hh
  have hss : s^2 = (3:ℝ)/4 := by
    change Real.sqrt (1-(1:ℝ)/4)^2 = (3:ℝ)/4
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 1-(1:ℝ)/4)]
    norm_num
  have hsq : A^2+14*A+1 = 0 := by
    nlinarith [congrArg (fun x : ℝ => A*x) hsum]
  have hf : (A-(-7-8*s))*(A-(-7+8*s)) = 0 := by
    nlinarith [hsq,hss]
  refine ⟨a,b,hab,?_,hv0,hvt⟩
  rcases mul_eq_zero.mp hf with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- At t = 3/4 the MPVT radical is rational. The valuation is taken
in the actual rational number field, with the residue cardinality of
its prime. The two roots are identified, rather than assumed.
The selected auxiliary prime and motive-field correspondence remain
separate obligations. -/
theorem quarter_upper_exact_prime_valuation
    (P : Ideal (𝓞 ℚ)) [P.IsMaximal] (hP : P ≠ ⊥)
    (h3 : (3 : 𝓞 ℚ) ∉ P) :
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨P, inferInstance, hP⟩
    let R := ↥(v.valuationSubringAtPrime ℚ)
    letI : IsLocalization P.primeCompl R :=
      IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        (R := 𝓞 ℚ) (K := ℚ) v
    letI : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) hP R
    Real.sqrt (1-(3:ℝ)/4) = 1/2 ∧
    ∃ a b : R, a*b = 1 ∧
      (((a : ℚ) = -3) ∨ ((a : ℚ) = -1/3)) ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 ℚ) ⧸ P)-1)-1) ≠ 0 ∧
      IsDiscreteValuationRing.addVal R (a^(Nat.card ((𝓞 ℚ) ⧸ P)-1)-1) ≠ ⊤ := by
  classical
  dsimp only
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨P, inferInstance, hP⟩
  let R := ↥(v.valuationSubringAtPrime ℚ)
  letI : IsLocalization P.primeCompl R :=
    IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
      (R := 𝓞 ℚ) (K := ℚ) v
  letI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) hP R
  have hrad : Real.sqrt (1-(3:ℝ)/4) = 1/2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ 1-(3:ℝ)/4)
    have hn := Real.sqrt_nonneg (1-(3:ℝ)/4)
    nlinarith
  obtain ⟨a,b,hab,hs,hv0,hvt⟩ :=
    quarter_number_field_prime_valuation P hP (Rat.castHom ℝ) (3/4)
      (Or.inr ⟨rfl,h3⟩)
  let A : ℝ := ((a : ℚ) : ℝ)
  let B : ℝ := ((b : ℚ) : ℝ)
  have hsum : A+B = -(10:ℝ)/3 := by
    change A+B = 2-4/(3/4:ℝ) at hs
    norm_num at hs ⊢
    exact hs
  have hprod : A*B = 1 := by
    have hh := congrArg (fun x : R => ((x : ℚ) : ℝ)) hab
    push_cast at hh
    exact hh
  have hsq : A^2+(10:ℝ)/3*A+1 = 0 := by
    nlinarith [congrArg (fun x : ℝ => A*x) hsum]
  have hf : (A+3)*(A+1/3) = 0 := by nlinarith [hsq]
  refine ⟨hrad,a,b,hab,?_,hv0,hvt⟩
  rcases mul_eq_zero.mp hf with h|h
  · left
    have ha : A = -3 := by linarith
    change ((a : ℚ) : ℝ) = -3 at ha
    exact_mod_cast ha
  · right
    have ha : A = -1/3 := by linarith
    change ((a : ℚ) : ℝ) = -1/3 at ha
    exact_mod_cast ha

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- At the upper quarter point, construct the actual prime of the
rational root field above the selected auxiliary prime p. Its residue
field is ZMod p, so the exponent in MPVT (5) is p-1, not an abstract
residue cardinal. This does not assert the motive-field local type. -/
theorem quarter_upper_selected_prime_valuation
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (P : Ideal (𝓞 ℚ)) (hmax : P.IsMaximal) (hP : P ≠ ⊥),
      (p : 𝓞 ℚ) ∈ P ∧ (3 : 𝓞 ℚ) ∉ P ∧
      Nat.card ((𝓞 ℚ) ⧸ P) = p ∧
      letI : P.IsMaximal := hmax
      let v : HeightOneSpectrum (𝓞 ℚ) := ⟨P, hmax.isPrime, hP⟩
      let R := ↥(v.valuationSubringAtPrime ℚ)
      letI : IsLocalization P.primeCompl R :=
        IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
          (R := 𝓞 ℚ) (K := ℚ) v
      letI : IsDiscreteValuationRing R :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) hP R
      ∃ a b : R, a*b = 1 ∧
        (((a : ℚ) = -3) ∨ ((a : ℚ) = -1/3)) ∧
        IsDiscreteValuationRing.addVal R (a^(p-1)-1) ≠ 0 ∧
        IsDiscreteValuationRing.addVal R (a^(p-1)-1) ≠ ⊤ := by
  classical
  let f : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hf : Function.Surjective f :=
    (ZMod.intCast_surjective (n := p)).comp Rat.ringOfIntegersEquiv.surjective
  let P := RingHom.ker f
  have hm : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  letI : P.IsMaximal := hm
  have hpP : (p : 𝓞 ℚ) ∈ P := by
    change f (p : 𝓞 ℚ) = 0
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p)
  have hP : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpP
    exact (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hpP
  have h3 : (3 : 𝓞 ℚ) ∉ P := by
    intro h
    change f (3 : 𝓞 ℚ) = 0 at h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat, map_ofNat] using h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).1 h'
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hc : Nat.card ((𝓞 ℚ) ⧸ P) = p := by
    let e := RingHom.quotientKerEquivOfSurjective hf
    calc
      Nat.card ((𝓞 ℚ) ⧸ P) = Nat.card (ZMod p) := Nat.card_congr e.toEquiv
      _ = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨P,hm,hP,hpP,h3,hc,?_⟩
  obtain ⟨_,a,b,hab,ha,hv0,hvt⟩ := quarter_upper_exact_prime_valuation P hP h3
  rw [hc] at hv0 hvt
  exact ⟨a,b,hab,ha,hv0,hvt⟩

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField Polynomial
noncomputable section

private theorem residue_scalar_of_finrank_one
    (k E : Type*) [Field k] [Field E] [Algebra k E]
    (h : Module.finrank k E = 1) (z : E) :
    ∃ c : k, algebraMap k E c = z := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (K := k) (V := E) (1 : E) one_ne_zero).mp h z
  exact ⟨c, by simpa only [Algebra.smul_def, mul_one] using hc⟩

set_option maxHeartbeats 2000000 in
/-- The residue cardinality of the exact lower-quarter-point root field
at a prime above an auxiliary rational prime for which 3 is nonsquare
is p^2. The bound is obtained from the actual quadratic polynomial of
the generating radical, and residue degree one is excluded by reduction
of its integral radical. The existence/uniqueness of the prime and the
motive-field completion are separate obligations. -/
theorem quarter_lower_exact_residue_cardinality
    (p : ℕ) [Fact p.Prime] (hn : ¬ IsSquare (3 : ZMod p)) :
    let s := Real.sqrt (1-(1:ℝ)/4)
    let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
    letI : NumberField L := quarter_lower_exact_root_field.1
    ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal]
      [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
      [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal],
      Nat.card ((𝓞 L) ⧸ Q) = p^2 := by
  classical
  dsimp only
  let s := Real.sqrt (1-(1:ℝ)/4)
  let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
  letI : NumberField L := quarter_lower_exact_root_field.1
  intro Q hmax hover hRmax
  let R : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  letI : Q.IsMaximal := hmax
  letI : Q.LiesOver R := hover
  letI : R.IsMaximal := hRmax
  have hs : s^2 = (3:ℝ)/4 := by
    change Real.sqrt (1-(1:ℝ)/4)^2 = (3:ℝ)/4
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 1-(1:ℝ)/4)]
    norm_num
  let f : ℚ[X] := X^2 - C ((3:ℚ)/4)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C ((3:ℚ)/4)
    (n := 2) (by decide)
  have hf : Polynomial.aeval s f = 0 := by
    simp [f,hs] <;> norm_num
  have hi : IsIntegral ℚ s := ⟨f,hm,hf⟩
  have hdeg : Module.finrank ℚ L ≤ 2 := by
    change Module.finrank ℚ (IntermediateField.adjoin ℚ ({s} : Set ℝ)) ≤ 2
    rw [IntermediateField.adjoin.finrank hi]
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ s hf) hm.ne_zero
    rw [show f.natDegree = 2 from
      Polynomial.natDegree_X_pow_sub_C (n := 2) ((3:ℚ)/4)] at h
    exact h
  have hR0 : R ≠ ⊥ := by
    intro he
    have hpR : (p : ℤ) ∈ R := Ideal.subset_span (by simp)
    rw [he, Ideal.mem_bot] at hpR
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpR
  have hnot : Q.inertiaDeg ℤ ≠ 1 := by
    intro h
    have hd : Module.finrank (ℤ ⧸ R) ((𝓞 L) ⧸ Q) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal R Q]
      exact h
    obtain ⟨y,hy⟩ : ∃ y : 𝓞 L, y^2 = 3 := quarter_lower_exact_root_field.2
    let z := Ideal.Quotient.mk Q y
    have hz : z*z = (3 : (𝓞 L) ⧸ Q) := by
      dsimp [z]
      rw [← map_mul, ← pow_two, hy]
      exact map_ofNat (Ideal.Quotient.mk Q) 3
    -- Quotient fields are reducible non-instances in Mathlib. Supply them
    -- explicitly rather than asking typeclass search to unfold the radical field.
    letI : Field (ℤ ⧸ R) := Ideal.Quotient.field R
    letI : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
    obtain ⟨c,hc'⟩ := residue_scalar_of_finrank_one
      (ℤ ⧸ R) ((𝓞 L) ⧸ Q) hd z
    have hc2 : c*c = (3 : ℤ ⧸ R) := by
      apply (algebraMap (ℤ ⧸ R) ((𝓞 L) ⧸ Q)).injective
      rw [map_mul,hc',hz]
      exact (map_ofNat (algebraMap (ℤ ⧸ R) ((𝓞 L) ⧸ Q)) 3).symm
    let e : (ℤ ⧸ R) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    apply hn
    refine ⟨e c,?_⟩
    have h3 := congrArg e hc2
    simpa only [map_mul,map_ofNat] using h3.symm
  have hpos : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  have hle : Q.inertiaDeg ℤ ≤ 2 := by
    rw [← Ideal.inertiaDeg'_eq_inertiaDeg R Q]
    exact (Ideal.inertiaDeg_le_finrank (𝓞 L) ℚ L Q hR0).trans hdeg
  have htwo : Q.inertiaDeg ℤ = 2 := by omega
  have hd : Module.finrank (ℤ ⧸ R) ((𝓞 L) ⧸ Q) = 2 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal R Q]
    exact htwo
  have hc : Nat.card (ℤ ⧸ R) = p := by
    let e : (ℤ ⧸ R) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    calc
      Nat.card (ℤ ⧸ R) = Nat.card (ZMod p) := Nat.card_congr e.toEquiv
      _ = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  -- The field instances inside hnot are local to that subproof.
  letI : Field (ℤ ⧸ R) := Ideal.Quotient.field R
  letI : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  rw [Module.natCard_eq_pow_finrank (K := ℤ ⧸ R), hc, hd]

end
end PaperIII.RevisedModularity


namespace PaperIII.RevisedModularity
open NumberField Polynomial
noncomputable section

/-- Construct the unique unramified prime of the actual lower-quarter
radical field over a prime at which 3 is nonsquare. The local motive
comparison is a separate obligation. -/
set_option maxHeartbeats 6000000 in
theorem quarter_lower_exact_inert_prime
    (p : ℕ) [Fact p.Prime] (hn : ¬ IsSquare (3 : ZMod p)) :
    let s := Real.sqrt (1-(1:ℝ)/4)
    let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
    letI : NumberField L := quarter_lower_exact_root_field.1
    let R : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver R ∧
      R.ramificationIdx' Q = 1 ∧ R.inertiaDeg' Q = 2 ∧
      Nat.card ((𝓞 L) ⧸ Q) = p^2 ∧
      IsDedekindDomain.primesOverFinset R (𝓞 L) = {Q} := by
  classical
  dsimp only
  let s := Real.sqrt (1-(1:ℝ)/4)
  let L := IntermediateField.adjoin ℚ ({s} : Set ℝ)
  letI : NumberField L := quarter_lower_exact_root_field.1
  let R : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  let e : (ℤ ⧸ R) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let φ : ℤ →+* ZMod p := e.toRingHom.comp (Ideal.Quotient.mk R)
  have hker : RingHom.ker φ = R := by
    ext x
    change e (Ideal.Quotient.mk R x) = 0 ↔ x ∈ R
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsur : Function.Surjective φ :=
    e.surjective.comp Ideal.Quotient.mk_surjective
  have hmax : R.IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective φ hsur
  letI : R.IsMaximal := hmax
  have hR0 : R ≠ ⊥ := by
    intro he
    have hpR : (p : ℤ) ∈ R := Ideal.subset_span (by simp)
    rw [he, Ideal.mem_bot] at hpR
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpR
  have hs : s^2 = (3:ℝ)/4 := by
    change Real.sqrt (1-(1:ℝ)/4)^2 = (3:ℝ)/4
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 1-(1:ℝ)/4)]
    norm_num
  let f : ℚ[X] := X^2 - C ((3:ℚ)/4)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C ((3:ℚ)/4)
    (n := 2) (by decide)
  have hf : Polynomial.aeval s f = 0 := by
    simp [f,hs] <;> norm_num
  have hi : IsIntegral ℚ s := ⟨f,hm,hf⟩
  have hdeg : Module.finrank ℚ L ≤ 2 := by
    change Module.finrank ℚ (IntermediateField.adjoin ℚ ({s} : Set ℝ)) ≤ 2
    rw [IntermediateField.adjoin.finrank hi]
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ s hf) hm.ne_zero
    rw [show f.natDegree = 2 from
      Polynomial.natDegree_X_pow_sub_C (n := 2) ((3:ℚ)/4)] at h
    exact h
  have hc : Nat.card (ℤ ⧸ R) = p := by
    calc
      Nat.card (ℤ ⧸ R) = Nat.card (ZMod p) := Nat.card_congr e.toEquiv
      _ = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  let S := IsDedekindDomain.primesOverFinset R (𝓞 L)
  have hsum : (∑ Q ∈ S, R.ramificationIdx' Q * R.inertiaDeg' Q) =
      Module.finrank ℚ L := by
    exact Ideal.sum_ramification_inertia (𝓞 L) ℚ L hR0
  have hterm (Q : Ideal (𝓞 L)) (hQ : Q ∈ S) :
      R.ramificationIdx' Q = 1 ∧ R.inertiaDeg' Q = 2 ∧
      Nat.card ((𝓞 L) ⧸ Q) = p^2 := by
    have h := (IsDedekindDomain.mem_primesOverFinset_iff hR0 (𝓞 L)).mp hQ
    letI : Q.IsPrime := by
      first | exact h.1 | exact h.1.isPrime
    letI : Q.LiesOver R := h.2
    letI : Q.IsMaximal := by
      apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) Q
      rw [← (show Q.LiesOver R from inferInstance).over]
      infer_instance
    have hcard : Nat.card ((𝓞 L) ⧸ Q) = p^2 :=
      quarter_lower_exact_residue_cardinality p hn Q
    letI : Field (ℤ ⧸ R) := Ideal.Quotient.field R
    letI : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
    have hpow := Module.natCard_eq_pow_finrank (K := ℤ ⧸ R)
      (V := ((𝓞 L) ⧸ Q))
    rw [hcard, hc] at hpow
    have hd : Module.finrank (ℤ ⧸ R) ((𝓞 L) ⧸ Q) = 2 :=
      (Nat.pow_right_injective (Fact.out : p.Prime).two_le) hpow.symm
    have hfd : R.inertiaDeg' Q = 2 := by
      rw [Ideal.inertiaDeg'_eq_inertiaDeg R Q,
        Ideal.inertiaDeg_eq_of_isMaximal R Q]
      exact hd
    have he : 0 < R.ramificationIdx' Q :=
      Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q hR0)
    have hbound : R.ramificationIdx' Q * R.inertiaDeg' Q ≤ Module.finrank ℚ L := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hQ]
      exact Nat.le_add_right _ _
    rw [hfd] at hbound
    exact ⟨by omega, hfd, hcard⟩
  have hconst : (∑ Q ∈ S, R.ramificationIdx' Q * R.inertiaDeg' Q) =
      ∑ _Q ∈ S, (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro Q hQ
    obtain ⟨he,hf',_⟩ := hterm Q hQ
    rw [he,hf',one_mul]
  have hcount : (∑ _Q ∈ S, (2 : ℕ)) = S.card * 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul] <;> rfl
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hsize : S.card = 1 := by omega
  obtain ⟨Q,hQset⟩ := Finset.card_eq_one.mp hsize
  have hQ : Q ∈ S := by rw [hQset]; simp
  have h := (IsDedekindDomain.mem_primesOverFinset_iff hR0 (𝓞 L)).mp hQ
  letI : Q.IsPrime := by
    first | exact h.1 | exact h.1.isPrime
  letI : Q.LiesOver R := h.2
  letI : Q.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) Q
    rw [← (show Q.LiesOver R from inferInstance).over]
    infer_instance
  obtain ⟨he,hf',hcard⟩ := hterm Q hQ
  exact ⟨Q,inferInstance,inferInstance,he,hf',hcard,hQset⟩

end
end PaperIII.RevisedModularity
