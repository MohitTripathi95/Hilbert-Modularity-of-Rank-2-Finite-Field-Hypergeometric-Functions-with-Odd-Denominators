import PaperIII.LevelFiveGlobalDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! Integral affine charts over any characteristic-zero coefficient field.
Eisenstein at a simple root of the branch polynomial. This is a
prerequisite for geometric connectedness; the base-change and global
connectedness assertions still require scheme-level proof. -/
namespace PaperIII.LevelFiveIntegralCharts
open Polynomial
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveChartRankTwo
open LevelFiveBranchGeometry
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem simple_root_ideal_prime (z : K) :
    (Ideal.span ({X-C z} : Set K[X])).IsPrime := by
  have he : Ideal.span ({X-C z} : Set K[X]) = RingHom.ker (evalRingHom z) := by
    ext q
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, dvd_iff_isRoot]
    rfl
  rw [he]
  exact RingHom.ker_isPrime (evalRingHom z)

theorem simple_root_not_square_dvd (p : K[X]) (z : K)
    (hd : p.derivative.eval z ≠ 0) : ¬ (X-C z)^2 ∣ p := by
  rintro ⟨q,hq⟩
  apply hd
  rw [hq]
  simp [pow_two, Polynomial.derivative_mul]

theorem quadratic_eisenstein_at_simple_root (p : K[X]) (z : K)
    (hz : p.eval z = 0) (hd : p.derivative.eval z ≠ 0) :
    (eqn p).IsEisensteinAt (Ideal.span ({X-C z} : Set K[X])) := by
  let I : Ideal K[X] := Ideal.span {X-C z}
  have hI : I.IsPrime := simple_root_ideal_prime z
  have hp : p ∈ I := Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr hz)
  have hpn : p ∉ I^2 := by
    change p ∉ (Ideal.span ({X-C z} : Set K[X]))^2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact simple_root_not_square_dvd p z hd
  apply (equation_monic p).isEisensteinAt_of_mem_of_notMem hI.ne_top
  · intro n hn
    rw [equation_degree] at hn
    have hh : n=0 ∨ n=1 := by omega
    rcases hh with rfl | rfl
    · have hc : (eqn p).coeff 0 = -p := by norm_num [eqn,coeff_sub,coeff_X_pow,coeff_C]
      rw [hc]
      exact I.neg_mem hp
    · have hc : (eqn p).coeff 1 = 0 := by norm_num [eqn,coeff_sub,coeff_X_pow,coeff_C]
      rw [hc]
      exact I.zero_mem
  · have hc : (eqn p).coeff 0 = -p := by norm_num [eqn,coeff_sub,coeff_X_pow,coeff_C]
    rw [hc]
    intro h
    exact hpn (by simpa using (I^2).neg_mem h)

/-- Isolate the generic UFD-to-prime step from the concrete chart algebra.
The proof does not need to unfold the nested polynomial quotient. -/
private theorem domain_of_irreducible_polynomial
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R[X]]
    (f : R[X]) (hf : Irreducible f) : IsDomain (AdjoinRoot f) :=
  AdjoinRoot.isDomain_of_prime (f := f) hf.prime

theorem chart_domain_of_simple_root (p : K[X]) (z : K)
    (hz : p.eval z=0) (hd : p.derivative.eval z ≠ 0) :
    IsDomain (ChartRing p) := by
  have h := quadratic_eisenstein_at_simple_root p z hz hd
  have hirr : Irreducible (eqn p) :=
    h.irreducible (simple_root_ideal_prime z) (equation_monic p).isPrimitive
      (by rw [equation_degree]; decide)
  change IsDomain (AdjoinRoot (eqn p))
  haveI : UniqueFactorizationMonoid ((K[X])[X]) := inferInstance
  exact domain_of_irreducible_polynomial (R := K[X]) (eqn p) hirr

theorem sextic_chart_domain (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    IsDomain (ChartRing (sextic t)) := by
  have hz : (sextic t).eval 2 = 0 := by rw [sextic_eval]; ring
  exact chart_domain_of_simple_root _ 2 hz (no_multiple_root t 2 ht ht1 hz)

theorem infinity_chart_domain (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    IsDomain (ChartRing (infinitySextic t)) := by
  have hz : (infinitySextic t).eval (1/2) = 0 := by
    rw [infinity_eval,infinityPolynomial]
    have h : (1:K)-2*(1/2)=0 := by norm_num
    rw [h,zero_mul]
  exact chart_domain_of_simple_root _ (1/2) hz (infinity_no_multiple_root t (1/2) ht ht1 hz)

theorem both_chart_domains (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    IsDomain (ChartRing (sextic t)) ∧ IsDomain (ChartRing (infinitySextic t)) :=
  ⟨sextic_chart_domain t ht ht1,infinity_chart_domain t ht ht1⟩

end
end PaperIII.LevelFiveIntegralCharts
