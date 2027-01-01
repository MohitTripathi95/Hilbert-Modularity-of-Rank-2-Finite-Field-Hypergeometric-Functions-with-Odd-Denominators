import PaperIII.LevelFiveGlobalDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Smooth.Basic

/-! Smoothness candidates for the actual chart algebras, not merely
geometric pointwise nonsingularity. Use the square-zero lifting criterion
and a Bezout identity for a separable polynomial. No new axioms. -/
namespace PaperIII.LevelFiveSmoothCharts
open Polynomial AlgebraicGeometry
open LevelFiveSexticGeometry LevelFiveChartOverlap LevelFiveChartRankTwo
open LevelFiveBranchGeometry
noncomputable section
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [CharZero K]

theorem chart_root_square (p : K[X]) :
    (AdjoinRoot.root (eqn p)) ^ 2 = AdjoinRoot.of (eqn p) p := by
  have h := AdjoinRoot.eval₂_root (eqn p)
  change Polynomial.eval₂ (AdjoinRoot.of (eqn p)) (AdjoinRoot.root (eqn p))
    (X^2-C p) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

theorem chart_hom_polynomial {B : Type*} [CommRing B] [Algebra K B]
    (p r : K[X]) (f : ChartRing p →ₐ[K] B) :
    f (AdjoinRoot.of (eqn p) r) = aeval (f (horizontal p)) r := by
  have h : f.comp (IsScalarTower.toAlgHom K K[X] (ChartRing p)) =
      aeval (f (horizontal p)) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun h r

theorem chart_hom_ext {B : Type*} [CommRing B] [Algebra K B]
    (p : K[X]) (f g : ChartRing p →ₐ[K] B)
    (hx : f (horizontal p) = g (horizontal p))
    (hy : f (AdjoinRoot.root (eqn p)) = g (AdjoinRoot.root (eqn p))) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change f (AdjoinRoot.of (eqn p) r) = g (AdjoinRoot.of (eqn p) r)
    rw [chart_hom_polynomial, chart_hom_polynomial, hx]
  · exact hy

theorem aeval_transport {B D : Type*} [CommRing B] [CommRing D] [Algebra K B] [Algebra K D]
    (q : B →ₐ[K] D) (x : B) (p : K[X]) :
    q (aeval x p) = aeval (q x) p := by
  have h : q.comp (aeval x) = aeval (q x) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h p

private theorem ringHom_bezout_transport {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c d : R) (h : a*b+c*d=1) :
    f a * f b + f c * f d = 1 := by
  calc
    _ = f (a*b) + f (c*d) := congrArg₂ (· + ·) (f.map_mul a b).symm (f.map_mul c d).symm
    _ = f (a*b+c*d) := (f.map_add _ _).symm
    _ = f 1 := congrArg f h
    _ = 1 := f.map_one

theorem chart_jacobian_bezout (p : K[X]) (hp : p.Separable) :
    ∃ a b : ChartRing p,
      a * AdjoinRoot.root (eqn p) + b * AdjoinRoot.of (eqn p) p.derivative = 1 := by
  obtain ⟨a,b,h⟩ := (Polynomial.separable_def' p).mp hp
  refine ⟨AdjoinRoot.of (eqn p) a * AdjoinRoot.root (eqn p),
    AdjoinRoot.of (eqn p) b, ?_⟩
  let φ : K[X] →+* ChartRing p := AdjoinRoot.of (eqn p)
  have h' : φ a * φ p + φ b * φ p.derivative = 1 :=
    ringHom_bezout_transport φ a p b p.derivative h
  change (φ a * AdjoinRoot.root (eqn p)) * AdjoinRoot.root (eqn p) +
    φ b * φ p.derivative = 1
  rw [mul_assoc, ← pow_two, chart_root_square p]
  exact h'

theorem infinity_separable (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (infinitySextic t).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (infinitySextic t) (infinitySextic t).derivative).mpr
  intro x
  have h0 : algebraMap K (AlgebraicClosure K) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  have h1 : algebraMap K (AlgebraicClosure K) t ≠ 1 := by
    intro h
    apply ht1
    apply (algebraMap K (AlgebraicClosure K)).injective
    simpa only [map_one] using h
  have hm : (infinitySextic t).map (algebraMap K (AlgebraicClosure K)) =
      infinitySextic (algebraMap K (AlgebraicClosure K) t) := by
    simp only [infinitySextic, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_sub,map_mul,map_ofNat,Polynomial.map_one,Polynomial.map_ofNat]
  by_cases hx : aeval x (infinitySextic t) = 0
  · right
    have hx' : (infinitySextic (algebraMap K (AlgebraicClosure K) t)).eval x = 0 := by
      rw [← hm, eval_map_algebraMap]
      exact hx
    have hd := infinity_no_multiple_root (algebraMap K (AlgebraicClosure K) t) x h0 h1 hx'
    intro hz
    apply hd
    rw [← hm, derivative_map, eval_map_algebraMap]
    exact hz
  · exact Or.inl hx

/-- One Newton correction solves the actual quadratic equation across
a square-zero extension. The coefficients come from Bezout for p,p'. -/
theorem square_zero_correction {B : Type*} [CommRing B] [Algebra K B]
    (p a b : K[X]) (hab : a*p+b*p.derivative=1) (x y : B)
    (he : (y^2 - aeval x p)^2 = 0) :
    (y - (aeval x a)*y*(algebraMap K B (1/2 : K))*(y^2-aeval x p))^2 =
      aeval (x + (aeval x b)*(y^2-aeval x p)) p := by
  let e := y^2 - aeval x p
  let A := aeval x a
  let C := aeval x b
  let P := aeval x p
  let D := aeval x p.derivative
  let h := algebraMap K B (1/2 : K)
  have hE : e = y^2-P := rfl
  have hE2 : e^2 = 0 := he
  have hB : A*P+C*D=1 := by
    have hh := congrArg (aeval x) hab
    simpa only [map_add,map_mul,map_one] using hh
  have hH : (2 : B)*h=1 := by
    dsimp [h]
    rw [← map_ofNat (algebraMap K B) 2, ← map_mul]
    norm_num
  have hz : (C*e)^2=0 := by rw [mul_pow,hE2,mul_zero]
  change (y-A*y*h*e)^2 = aeval (x+C*e) p
  rw [Polynomial.aeval_add_of_sq_eq_zero p x (C*e) hz]
  change (y-A*y*h*e)^2 = P+D*(C*e)
  linear_combination (A*e-1)*hE - e*hB - A*y^2*e*hH + ((A*y*h)^2-A)*hE2

theorem chart_formally_smooth (p : K[X]) (hp : p.Separable) :
    Algebra.FormallySmooth K (ChartRing p) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let q : B →ₐ[K] B ⧸ I := Ideal.Quotient.mkₐ K I
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (f (horizontal p))
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root (eqn p)))
  change q x = f (horizontal p) at hx
  change q y = f (AdjoinRoot.root (eqn p)) at hy
  have hr : (f (AdjoinRoot.root (eqn p)))^2 = aeval (f (horizontal p)) p := by
    have h := congrArg f (chart_root_square p)
    rw [map_pow, chart_hom_polynomial] at h
    exact h
  let e := y^2-aeval x p
  have hqe : q e = 0 := by
    dsimp [e]
    rw [map_sub,map_pow,aeval_transport,hx,hy,hr,sub_self]
  have heI : e ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hqe
  have he2 : e^2=0 := by
    have h := Ideal.mul_mem_mul heI heI
    rw [← pow_two, hI, Ideal.mem_bot] at h
    simpa only [pow_two] using h
  obtain ⟨a,b,hab⟩ := (Polynomial.separable_def' p).mp hp
  let x' := x + aeval x b * e
  let y' := y - aeval x a * y * algebraMap K B (1/2 : K) * e
  have hx' : q x' = f (horizontal p) := by
    simp only [x',map_add,map_mul,hqe,mul_zero,add_zero,hx]
  have hy' : q y' = f (AdjoinRoot.root (eqn p)) := by
    simp only [y',map_sub,map_mul,hqe,mul_zero,sub_zero,hy]
  have hrel : (eqn p).eval₂ (aeval x' : K[X] →ₐ[K] B).toRingHom y' = 0 := by
    change Polynomial.eval₂ (aeval x' : K[X] →ₐ[K] B).toRingHom y' (X^2-C p)=0
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (square_zero_correction p a b hab x y he2)
  let g : ChartRing p →ₐ[K] B := AdjoinRoot.liftAlgHom (eqn p) (aeval x') y' hrel
  refine ⟨g, ?_⟩
  apply chart_hom_ext p
  · change q (g (horizontal p)) = f (horizontal p)
    have hg : g (horizontal p) = x' := by
      change AdjoinRoot.liftAlgHom (eqn p) (aeval x') y' hrel
        (AdjoinRoot.of (eqn p) X) = x'
      rw [AdjoinRoot.liftAlgHom_of, aeval_X]
    rw [hg,hx']
  · change q (g (AdjoinRoot.root (eqn p))) = f (AdjoinRoot.root (eqn p))
    have hg : g (AdjoinRoot.root (eqn p)) = y' := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hg,hy']

theorem chart_algebra_smooth (p : K[X]) (hp : p.Separable) :
    Algebra.Smooth K (ChartRing p) :=
  ⟨chart_formally_smooth p hp, inferInstance⟩

theorem affine_chart_smooth (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Algebra.Smooth K (ChartRing (sextic t)) :=
  chart_algebra_smooth _ (sextic_separable t ht ht1)

theorem infinity_chart_smooth (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Algebra.Smooth K (ChartRing (infinitySextic t)) :=
  chart_algebra_smooth _ (infinity_separable t ht ht1)

/-- A simple root at 2 rules out a polynomial square, a prerequisite
for the geometric integral/function-field comparison. -/
theorem sextic_not_polynomial_square (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ ∃ q : K[X], sextic t = q^2 := by
  rintro ⟨q,hq⟩
  have hz : (sextic t).eval 2 = 0 := by rw [sextic_eval]; ring
  have hqz : q.eval 2 = 0 := by
    rw [hq,eval_pow] at hz
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hz)).elim id id
  apply no_multiple_root t 2 ht ht1 hz
  rw [hq,pow_two,derivative_mul,eval_add,eval_mul,eval_mul,hqz,zero_mul,mul_zero,zero_add]

end
end PaperIII.LevelFiveSmoothCharts
