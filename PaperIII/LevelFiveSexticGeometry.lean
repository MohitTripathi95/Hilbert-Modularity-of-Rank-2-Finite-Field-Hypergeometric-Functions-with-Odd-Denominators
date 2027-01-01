import PaperIII.LevelFiveActualFixedField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The explicit quotient's affine double-cover chart, with a proof
that its sextic is separable over characteristic zero and its second
chart has no singular point at infinity. Gluing the two charts,
identifying the proper function field and constructing the Jacobian
and real multiplication remain separate obligations. -/
namespace PaperIII.LevelFiveSexticGeometry
open Polynomial AlgebraicGeometry
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def dicksonFive : K[X] := X^5-C 5*X^3+C 5*X

def sextic (t : K) : K[X] := (X-C 2)*(dicksonFive+C (2-4*t))

theorem sextic_degree (t : K) : (sextic t).natDegree = 6 := by
  unfold sextic dicksonFive
  compute_degree!

theorem sextic_eval (t x : K) :
    (sextic t).eval x = (x-2)*(x^5-5*x^3+5*x+2-4*t) := by
  simp only [sextic, dicksonFive, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
  ring

theorem sextic_derivative_eval (t x : K) :
    (sextic t).derivative.eval x =
      x^5-5*x^3+5*x+2-4*t+(x-2)* (5*(x^4-3*x^2+1)) := by
  simp [sextic,dicksonFive,Polynomial.derivative_mul,Polynomial.derivative_X_pow] <;> ring

theorem no_multiple_root (t x : K) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hx : (sextic t).eval x = 0) :
    (sextic t).derivative.eval x ≠ 0 := by
  intro hd
  rw [sextic_eval] at hx
  rw [sextic_derivative_eval] at hd
  rcases mul_eq_zero.mp hx with h | h
  · have he : x = 2 := sub_eq_zero.mp h
    subst x
    apply ht1
    linear_combination (-1/4 : K)*hd
  · have hne : x-2 ≠ 0 := by
      intro he
      have he' : x = 2 := sub_eq_zero.mp he
      subst x
      apply ht1
      linear_combination (-1/4 : K)*h
    have hprod : (x-2)*(5*(x^4-3*x^2+1)) = 0 := by
      linear_combination hd-h
    have hc : x^4-3*x^2+1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)).resolve_left (by norm_num)
    have hD : (x^5-5*x^3+5*x)^2 = 4 := by
      calc
        _ = 4+(x^2-4)*(x^4-3*x^2+1)^2 := by ring
        _ = 4 := by rw [hc]; ring
    have hval : x^5-5*x^3+5*x = 4*t-2 := by linear_combination h
    rw [hval] at hD
    have htz : t*(t-1) = 0 := by linear_combination (1/16 : K)*hD
    exact (mul_eq_zero.mp htz).elim ht (fun h' => ht1 (sub_eq_zero.mp h'))

theorem sextic_separable (t : K) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (sextic t).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (sextic t) (sextic t).derivative).mpr
  intro x
  have h0 : algebraMap K (AlgebraicClosure K) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  have h1 : algebraMap K (AlgebraicClosure K) t ≠ 1 := by
    intro h
    apply ht1
    apply (algebraMap K (AlgebraicClosure K)).injective
    simpa only [map_one] using h
  have hm : (sextic t).map (algebraMap K (AlgebraicClosure K)) =
      sextic (algebraMap K (AlgebraicClosure K) t) := by
    simp only [sextic, dicksonFive, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_sub, map_mul, map_ofNat]
    -- The remaining numerals are polynomial numerals, not field coefficients.
    simp only [Polynomial.map_ofNat]
  by_cases hx : aeval x (sextic t) = 0
  · right
    have hx' : (sextic (algebraMap K (AlgebraicClosure K) t)).eval x = 0 := by
      rw [← hm, eval_map_algebraMap]
      exact hx
    have hd := no_multiple_root (algebraMap K (AlgebraicClosure K) t) x h0 h1 hx'
    intro hz
    apply hd
    rw [← hm, derivative_map, eval_map_algebraMap]
    exact hz
  · exact Or.inl hx

def doubleEquation (t : K) : (K[X])[X] := X^2-C (sextic t)

abbrev affineRing (t : K) := AdjoinRoot (doubleEquation t)

def affineChart (t : K) : Scheme := Spec (CommRingCat.of (affineRing t))

def chartToLine (t : K) : affineChart t ⟶ Spec (CommRingCat.of (K[X])) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (affineRing t)))

theorem doubleEquation_monic (t : K) : (doubleEquation t).Monic :=
  monic_X_pow_sub_C _ (by decide)

theorem chart_finite (t : K) : IsFinite (chartToLine t) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (affineRing t))))
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K[X] (affineRing t)))).mpr
  change (algebraMap K[X] (affineRing t)).Finite
  rw [RingHom.finite_algebraMap]
  exact (doubleEquation_monic t).finite_adjoinRoot

/-- Reversed polynomial for the coordinate at infinity, where v=1/u
and w=v^3 times the affine square-root coordinate. -/
def infinityPolynomial (t : K) (v : K) : K :=
  (1-2*v)*(1-5*v^2+5*v^4+(2-4*t)*v^5)

theorem chart_overlap_equation (t u : K) (hu : u ≠ 0) :
    u⁻¹^6 * (sextic t).eval u = infinityPolynomial t u⁻¹ := by
  rw [sextic_eval,infinityPolynomial]
  field_simp [hu] <;> ring

theorem infinity_value (t : K) : infinityPolynomial t 0 = 1 := by
  simp [infinityPolynomial]

theorem infinity_nonzero_y_derivative (t w : K)
    (h : w^2 = infinityPolynomial t 0) : 2*w ≠ 0 := by
  rw [infinity_value] at h
  apply mul_ne_zero (by norm_num)
  intro hw
  rw [hw] at h
  norm_num at h

end
end PaperIII.LevelFiveSexticGeometry
