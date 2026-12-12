import PaperIII.ArchiveEulerScheme
import PaperIII.LevelFiveInvariantField
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Algebraic.Integral

/-! The genuine exponent-one Euler extension of the rational function
field, using the previously verified Eisenstein polynomial, not an
arbitrary ambient field satisfying the equation. Construct the
normalized coordinates and their field generation. The involution
and fixed field are instantiated in the next part of this module. -/
namespace PaperIII.LevelFiveEulerFunctionField
open Polynomial IntermediateField
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] (t : K)

def equation : (RatFunc K)[X] :=
  (ArchiveEulerScheme.eulerPolynomial 5 t).map (algebraMap K[X] (RatFunc K))

theorem equation_irreducible : Irreducible (equation t) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K) (ArchiveEulerScheme.euler_monic 5 t (by decide)).isPrimitive).mp
    (ArchiveEulerScheme.euler_irreducible 5 t (by decide))

instance equationFact : Fact (Irreducible (equation t)) := ⟨equation_irreducible t⟩

abbrev EulerField := AdjoinRoot (equation t)

def baseHom : K[X] →ₐ[K] EulerField t :=
  (IsScalarTower.toAlgHom K (RatFunc K) (EulerField t)).comp
    (IsScalarTower.toAlgHom K K[X] (RatFunc K))

theorem baseHom_injective : Function.Injective (baseHom t) :=
  (algebraMap (RatFunc K) (EulerField t)).injective.comp
    (IsFractionRing.injective K[X] (RatFunc K))

def xCoord : EulerField t := baseHom t X

def rawY : EulerField t := AdjoinRoot.root (equation t)

def normalizedY : EulerField t := rawY t/(1-xCoord t)

theorem coordinate_eval : (aeval (xCoord t) : K[X] →ₐ[K] EulerField t) = baseHom t := by
  apply Polynomial.algHom_ext
  rw [aeval_X]
  rfl

@[simp] theorem baseHom_C (a : K) :
    baseHom t (C a) = algebraMap K (EulerField t) a := by
  rw [← coordinate_eval,aeval_C]

theorem x_transcendental : Transcendental K (xCoord t) := by
  apply transcendental_iff_injective.mpr
  rw [coordinate_eval]
  exact baseHom_injective t

theorem x_ne_zero : xCoord t ≠ 0 := by
  intro h
  apply (Polynomial.X_ne_zero : (X:K[X]) ≠ 0)
  apply baseHom_injective t
  simpa [xCoord] using h

theorem one_sub_x_ne_zero : 1-xCoord t ≠ 0 := by
  have h : (1-X : K[X]) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : K[X] => p.coeff 0) h
    simpa using hh
  have hn : baseHom t (1-X : K[X]) ≠ 0 := by
    intro hz
    apply h
    exact baseHom_injective t (hz.trans (map_zero (baseHom t)).symm)
  simpa [xCoord] using hn

theorem other_branch_ne_zero : 1-algebraMap K (EulerField t) t*xCoord t ≠ 0 := by
  have h : (1-C t*X : K[X]) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : K[X] => p.coeff 0) h
    simpa using hh
  have hn : baseHom t (1-C t*X : K[X]) ≠ 0 := by
    intro hz
    apply h
    exact baseHom_injective t (hz.trans (map_zero (baseHom t)).symm)
  simpa [xCoord] using hn

theorem raw_equation :
    rawY t^5 = xCoord t*(1-xCoord t)^4*
      (1-algebraMap K (EulerField t) t*xCoord t) := by
  have h := AdjoinRoot.eval₂_root (equation t)
  change (equation t).eval₂ (algebraMap (RatFunc K) (EulerField t)) (rawY t) = 0 at h
  have he : equation t =
      X^5-C (algebraMap K[X] (RatFunc K) (ArchiveEulerScheme.branchPolynomial 5 t)) := by
    simp [equation,ArchiveEulerScheme.eulerPolynomial]
  have hh := (congrArg (fun p : (RatFunc K)[X] =>
    p.eval₂ (algebraMap (RatFunc K) (EulerField t)) (rawY t)) he).symm.trans h
  clear h
  change (aeval (rawY t)) (X^5-C (algebraMap K[X] (RatFunc K)
    (ArchiveEulerScheme.branchPolynomial 5 t))) = 0 at hh
  rw [map_sub,map_pow,aeval_X,aeval_C] at hh
  have h' := sub_eq_zero.mp hh
  change rawY t^5 = baseHom t (ArchiveEulerScheme.branchPolynomial 5 t) at h'
  simpa [ArchiveEulerScheme.branchPolynomial,xCoord,mul_assoc] using h'

theorem normalized_equation :
    normalizedY t^5 =
      GPRVInversionChart.eulerRatio (algebraMap K (EulerField t) t) (xCoord t) := by
  have h := raw_equation t
  have hr : rawY t^5 = xCoord t^1*(1-xCoord t)^(5-1)*
      (1-algebraMap K (EulerField t) t*xCoord t)^1 := by simpa using h
  have hn := (GPRVInversionChart.normalized_euler_equation 5 1 (by decide)
    (algebraMap K (EulerField t) t) (xCoord t) (rawY t)
    (one_sub_x_ne_zero t)).mp hr
  simpa [normalizedY] using hn

theorem normalized_ne_zero : normalizedY t ≠ 0 := by
  have hr : GPRVInversionChart.eulerRatio (algebraMap K (EulerField t) t) (xCoord t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (x_ne_zero t) (other_branch_ne_zero t)) (one_sub_x_ne_zero t)
  intro h
  have he := normalized_equation t
  rw [h,zero_pow (by decide : (5:ℕ) ≠ 0)] at he
  exact hr he.symm

theorem raw_recover : rawY t = normalizedY t*(1-xCoord t) := by
  unfold normalizedY
  exact (div_mul_cancel₀ _ (one_sub_x_ne_zero t)).symm

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
/-- Polynomial closure is proved with abstract rings, before specializing
to the deeply nested rational-function quotient. -/
private theorem polynomial_image_mem {R S : Type*} [CommRing R] [CommRing S]
    (f : R[X] →+* S) (P : S → Prop)
    (hadd : ∀ x y, P x → P y → P (x+y))
    (hmul : ∀ x y, P x → P y → P (x*y))
    (hpow : ∀ x, P x → ∀ n : ℕ, P (x^n))
    (hc : ∀ b : R, P (f (C b))) (hx : P (f X)) (p : R[X]) :
    P (f p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact Eq.mpr (congrArg P (f.map_add p q)) (hadd _ _ hp hq)
  | monomial n b =>
    have he : f (monomial n b) = f (C b) * (f X)^n :=
      (congrArg (fun q : R[X] => f q)
        (show monomial n b = C b * X^n from C_mul_X_pow_eq_monomial.symm)).trans
        ((f.map_mul (C b) (X^n)).trans
          (congrArg (fun z : S => f (C b) * z) (f.map_pow X n)))
    exact Eq.mpr (congrArg P he) (hmul _ _ (hc b) (hpow _ hx n))

set_option maxHeartbeats 2000000 in
/-- The actual Euler field is generated over the constant field by
the two normalized coordinates. -/
theorem normalized_generates :
    IntermediateField.adjoin K ({xCoord t,normalizedY t} : Set (EulerField t)) = ⊤ := by
  let Q := IntermediateField.adjoin K ({xCoord t,normalizedY t} : Set (EulerField t))
  have hx : xCoord t ∈ Q := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have hy : normalizedY t ∈ Q :=
    IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hr : rawY t ∈ Q := by rw [raw_recover t]; exact Q.mul_mem hy (Q.sub_mem Q.one_mem hx)
  have hpoly (p : K[X]) : baseHom t p ∈ Q := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Q.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      change baseHom t (C a)*xCoord t^n ∈ Q
      have ha : baseHom t (C a) = algebraMap K (EulerField t) a := by
        rw [← coordinate_eval,aeval_C]
      rw [ha]
      exact Q.mul_mem (Q.algebraMap_mem a) (pow_mem hx n)
  have hrat (a : RatFunc K) : algebraMap (RatFunc K) (EulerField t) a ∈ Q := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective K[X] a
    rw [map_div₀]
    exact Q.div_mem (hpoly p) (hpoly q)
  change Q = ⊤
  apply top_unique
  intro a ha
  clear ha
  let mk : (RatFunc K)[X] →+* EulerField t := AdjoinRoot.mk (equation t)
  have hc (b : RatFunc K) : mk (C b) ∈ Q := by
    change algebraMap (RatFunc K) (EulerField t) b ∈ Q
    exact hrat b
  have hx' : mk X ∈ Q := hr
  have hm (p : (RatFunc K)[X]) : mk p ∈ Q :=
    polynomial_image_mem mk (fun x : EulerField t => x ∈ Q)
      (fun _ _ hx hy => Q.add_mem hx hy)
      (fun _ _ hx hy => Q.mul_mem hx hy)
      (fun _ hx n => pow_mem hx n) hc hx' p
  induction a using AdjoinRoot.induction_on with
  | ih p => exact hm p

theorem inverse_x_transcendental (ht : t ≠ 0) :
    Transcendental K ((algebraMap K (EulerField t) t*xCoord t)⁻¹) := by
  intro h
  have ha : IsAlgebraic K (algebraMap K (EulerField t) t) := isAlgebraic_algebraMap t
  have hm := (ha.isIntegral.mul h.isIntegral).isAlgebraic
  have hi := (IsAlgebraic.inv_iff (R := K)).mpr hm
  have ht' : algebraMap K (EulerField t) t ≠ 0 := ((map_ne_zero (algebraMap K (EulerField t))).mpr ht)
  have he : (algebraMap K (EulerField t) t*
      (algebraMap K (EulerField t) t*xCoord t)⁻¹)⁻¹ = xCoord t := by
    field_simp [ht',x_ne_zero t]
    <;> ring
  rw [he] at hi
  exact x_transcendental t hi

def inverseBase (ht : t ≠ 0) : RatFunc K →ₐ[K] EulerField t :=
  IsFractionRing.liftAlgHom
    ((transcendental_iff_injective.mp (inverse_x_transcendental t ht)))

theorem inverseBase_polynomial (ht : t ≠ 0) (p : K[X]) :
    inverseBase t ht (algebraMap K[X] (RatFunc K) p) =
      aeval ((algebraMap K (EulerField t) t*xCoord t)⁻¹) p := by
  unfold inverseBase
  rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  rfl

set_option maxHeartbeats 2000000 in
/-- Extend inversion of the rational parameter to the actual
algebraic Euler field. The original root variable is recovered
from the inverted normalized coordinate. -/
theorem inverseRoot_equation (ht : t ≠ 0) :
    (equation t).eval₂ (inverseBase t ht).toRingHom
      ((1-(algebraMap K (EulerField t) t*xCoord t)⁻¹)*(normalizedY t)⁻¹) = 0 := by
  let a := algebraMap K (EulerField t) t
  let x := xCoord t
  let z := normalizedY t
  have ha : a ≠ 0 := ((map_ne_zero (algebraMap K (EulerField t))).mpr ht)
  have hx : x ≠ 0 := x_ne_zero t
  have h1 : 1-x ≠ 0 := one_sub_x_ne_zero t
  have h2 : 1-a*x ≠ 0 := other_branch_ne_zero t
  have hinv : 1-(a*x)⁻¹ ≠ 0 := by
    intro h
    have hh : (a*x)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    have hhh := congrArg Inv.inv hh
    simp only [inv_inv,inv_one] at hhh
    exact h2 (sub_eq_zero.mpr hhh.symm)
  have hz : z^5 = GPRVInversionChart.eulerRatio a x := normalized_equation t
  have hi := GPRVInversionChart.inversion_preserves_euler 5 1 a x z ha hx h1 h2
    (by simpa using hz)
  have hnorm : (((1-(a*x)⁻¹)*z⁻¹)/(1-(a*x)⁻¹))^5 =
      (GPRVInversionChart.eulerRatio a (a*x)⁻¹)^1 := by
    rw [mul_comm (1-(a*x)⁻¹),mul_div_cancel_right₀ _ hinv]
    exact hi
  have hraw := (GPRVInversionChart.normalized_euler_equation 5 1 (by decide)
    a (a*x)⁻¹ ((1-(a*x)⁻¹)*z⁻¹) hinv).mpr hnorm
  have he : equation t =
      X^5-C (algebraMap K[X] (RatFunc K) (ArchiveEulerScheme.branchPolynomial 5 t)) := by
    simp [equation,ArchiveEulerScheme.eulerPolynomial]
  refine (congrArg (fun p : (RatFunc K)[X] =>
    p.eval₂ (inverseBase t ht).toRingHom ((1-(a*x)⁻¹)*z⁻¹)) he).trans ?_
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  change ((1-(a*x)⁻¹)*z⁻¹)^5 -
    inverseBase t ht (algebraMap K[X] (RatFunc K) (ArchiveEulerScheme.branchPolynomial 5 t)) = 0
  rw [inverseBase_polynomial]
  apply sub_eq_zero.mpr
  simpa [ArchiveEulerScheme.branchPolynomial,a,x,z,mul_assoc] using hraw

def inversionHom (ht : t ≠ 0) : EulerField t →ₐ[K] EulerField t :=
  AdjoinRoot.liftAlgHom (equation t) (inverseBase t ht)
    ((1-(algebraMap K (EulerField t) t*xCoord t)⁻¹)*(normalizedY t)⁻¹)
    (inverseRoot_equation t ht)

theorem inversion_x (ht : t ≠ 0) :
    inversionHom t ht (xCoord t) = (algebraMap K (EulerField t) t*xCoord t)⁻¹ := by
  change inversionHom t ht (AdjoinRoot.of (equation t)
    (algebraMap K[X] (RatFunc K) X)) = _
  calc
    inversionHom t ht (AdjoinRoot.of (equation t) (algebraMap K[X] (RatFunc K) X)) =
        inverseBase t ht (algebraMap K[X] (RatFunc K) X) :=
      by unfold inversionHom; apply AdjoinRoot.liftAlgHom_of
    _ = _ := by rw [inverseBase_polynomial,aeval_X]

theorem inversion_y (ht : t ≠ 0) :
    inversionHom t ht (normalizedY t) = (normalizedY t)⁻¹ := by
  have ha : algebraMap K (EulerField t) t ≠ 0 := ((map_ne_zero (algebraMap K (EulerField t))).mpr ht)
  have h1 : 1-(algebraMap K (EulerField t) t*xCoord t)⁻¹ ≠ 0 := by
    intro h
    have hh := congrArg Inv.inv ((sub_eq_zero.mp h).symm)
    simp only [inv_inv,inv_one] at hh
    exact other_branch_ne_zero t (sub_eq_zero.mpr hh.symm)
  have hr : inversionHom t ht (rawY t) =
      (1-(algebraMap K (EulerField t) t*xCoord t)⁻¹)*(normalizedY t)⁻¹ := by
    unfold inversionHom rawY
    apply AdjoinRoot.liftAlgHom_root
  conv_lhs => unfold normalizedY
  rw [map_div₀,map_sub,map_one,inversion_x,hr]
  rw [mul_comm (1-(algebraMap K (EulerField t) t*xCoord t)⁻¹),mul_div_cancel_right₀ _ h1]

/-- The actual endomorphism is an involution because its square
fixes the generators of the whole Euler field. -/
theorem inversion_square (ht : t ≠ 0) :
    (inversionHom t ht).comp (inversionHom t ht) = AlgHom.id K (EulerField t) := by
  let g := (inversionHom t ht).comp (inversionHom t ht)
  let H : IntermediateField K (EulerField t) :=
    { carrier := {a | g a = a}
      zero_mem' := map_zero g
      one_mem' := map_one g
      add_mem' := by intro a b ha hb; change g a = a at ha; change g b = b at hb; simp [ha,hb]
      mul_mem' := by intro a b ha hb; change g a = a at ha; change g b = b at hb; simp [ha,hb]
      inv_mem' := by intro a ha; change g a = a at ha; simp [ha]
      algebraMap_mem' := g.commutes }
  have hx : xCoord t ∈ H := by
    change inversionHom t ht (inversionHom t ht (xCoord t)) = xCoord t
    rw [inversion_x,map_inv₀,map_mul,AlgHom.commutes,inversion_x]
    exact congrArg Prod.fst
      (GPRVInversionChart.inversion_twice (algebraMap K (EulerField t) t)
        (xCoord t) (normalizedY t) (((map_ne_zero (algebraMap K (EulerField t))).mpr ht)) (x_ne_zero t))
  have hy : normalizedY t ∈ H := by
    change inversionHom t ht (inversionHom t ht (normalizedY t)) = normalizedY t
    rw [inversion_y,map_inv₀,inversion_y,inv_inv]
  have hle : IntermediateField.adjoin K ({xCoord t,normalizedY t} : Set (EulerField t)) ≤ H := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    rcases ha with rfl | ha
    · exact hx
    · rw [Set.mem_singleton_iff] at ha
      subst a
      exact hy
  rw [normalized_generates] at hle
  apply AlgHom.ext
  intro a
  have hmem : a ∈ H := hle (by trivial)
  exact hmem

def inversion (ht : t ≠ 0) : EulerField t ≃ₐ[K] EulerField t :=
  AlgEquiv.ofAlgHom (inversionHom t ht) (inversionHom t ht)
    (inversion_square t ht) (inversion_square t ht)

end
end PaperIII.LevelFiveEulerFunctionField
