import Mathlib
import PaperIII.LevelFiveQuotientCoordinates

/-! Algebraic real multiplication on the involution-invariant part
of a primitive level-five deck representation. The input operators
must still be identified with the proper Euler curve's actual
cohomological actions; no geometric RM claim from abstract operators. -/
namespace PaperIII.LevelFiveRealOperator
noncomputable section
variable {A : Type*} [Ring A]

def realOperator (D : A) : A := D+D^4

theorem realOperator_quadratic (D : A) (h5 : D^5 = 1)
    (hprimitive : 1+D+D^2+D^3+D^4 = 0) :
    (realOperator D)^2 + realOperator D - 1 = 0 := by
  have h8 : D^8 = D^3 := by
    calc
      D^8 = D^3*D^5 := by rw [← pow_add]
      _ = _ := by rw [h5,mul_one]
  unfold realOperator
  calc
    (D+D^4)^2+(D+D^4)-1 =
        D^2+D^5+D^5+D^8+D+D^4-1 := by noncomm_ring
    _ = 1+D+D^2+D^3+D^4 := by rw [h5,h8]; noncomm_ring
    _ = 0 := hprimitive

theorem involution_commute_realOperator (D J : A) (h5 : D^5 = 1)
    (hJD : J*D = D^4*J) :
    J*realOperator D = realOperator D*J := by
  have hp (n : ℕ) : J*D^n = (D^4)^n*J := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,hJD,← mul_assoc]
  have h16 : (D^4)^4 = D := by
    rw [← pow_mul]
    change D^16 = D
    calc
      D^16 = D^15*D := by rw [← pow_succ]
      _ = (D^5)^3*D := by rw [← pow_mul]
      _ = D := by rw [h5,one_pow,one_mul]
  have h4 := hp 4
  rw [h16] at h4
  simp only [realOperator,mul_add,add_mul,hJD,h4]
  abel

theorem commuting_frobenius_realOperator (D F : A) (h : Commute F D) :
    Commute F (realOperator D) :=
  h.add_right (h.pow_right 4)

section Invariants
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]

def invariantSpace (J : Module.End C V) : Submodule C V where
  carrier := {v | J v = v}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change J a = a at ha; change J b = b at hb; simp [ha,hb]
  smul_mem' := by intro a v hv; change J v = v at hv; simp [hv]

theorem realOperator_preserves (D J : Module.End C V) (h5 : D^5 = 1)
    (hJD : J*D = D^4*J) (v : V) (hv : v ∈ invariantSpace J) :
    realOperator D v ∈ invariantSpace J := by
  change J v = v at hv
  change J (realOperator D v) = realOperator D v
  have h := congrArg (fun T : Module.End C V => T v)
    (involution_commute_realOperator D J h5 hJD)
  change J (realOperator D v) = realOperator D (J v) at h
  rw [hv] at h
  exact h

def invariantRealOperator (D J : Module.End C V) (h5 : D^5 = 1)
    (hJD : J*D = D^4*J) : Module.End C (invariantSpace J) :=
  (realOperator D).restrict (fun v hv => realOperator_preserves D J h5 hJD v hv)

end Invariants
end
end PaperIII.LevelFiveRealOperator
