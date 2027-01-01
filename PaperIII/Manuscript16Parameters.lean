import PaperIII.ActualAdmissibleNormalization
import PaperIII.ArchiveEulerScheme

/-! Exact arithmetic of the unshifted parameter representative in
Lemma 16, distinguishing it from the shifted Paper II datum. -/
namespace PaperIII.Manuscript16Parameters
noncomputable section

def upperA (N m : ℕ) : ℚ := (m : ℚ)/N
def upperB (N m : ℕ) : ℚ := 1-upperA N m
def lowerC : ℚ := 1
def lowerD : ℚ := 1

theorem generic_parameters (N m : ℕ) (hm : 0 < m) (hmN : m < N) :
    (∀ z : ℤ, upperA N m ≠ z ∧ upperB N m ≠ z) ∧
    upperA N m + upperB N m = 1 ∧ lowerC + lowerD = 2 := by
  obtain ⟨ha0,ha1,hb0,hb1⟩ := ActualAdmissibleNormalization.nonintegral_upper_parameters N m hm hmN
  refine ⟨?_,by simp [upperB],by norm_num [lowerC,lowerD]⟩
  intro z
  constructor
  · intro h
    change (m:ℚ)/N = (z:ℚ) at h
    rw [h] at ha0 ha1
    have h0 : (0:ℤ) < z := by exact_mod_cast ha0
    have h1 : z < (1:ℤ) := by exact_mod_cast ha1
    omega
  · intro h
    change 1-(m:ℚ)/N = (z:ℚ) at h
    rw [h] at hb0 hb1
    have h0 : (0:ℤ) < z := by exact_mod_cast hb0
    have h1 : z < (1:ℤ) := by exact_mod_cast hb1
    omega

theorem exact_euler_exponents (N m : ℕ) (hm : m ≤ N) (hN : N ≠ 0) :
    (lowerD-upperB N m)*(N:ℚ) = m ∧
    (upperB N m+1-lowerC)*(N:ℚ) = (N-m:ℕ) ∧
    (1+upperA N m-lowerD)*(N:ℚ) = m ∧
    (lowerD-1)*(N:ℚ) = 0 := by
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN
  simp only [upperA,upperB,lowerC,lowerD,Nat.cast_sub hm]
  constructor
  · field_simp
    <;> ring
  constructor
  · field_simp
    <;> ring
  constructor
  · field_simp
    <;> ring
  · ring

/-- The actual unshifted Euler equation for an arbitrary exponent m. -/
def radicand {K : Type*} [Field K] (N m : ℕ) (t : K) : Polynomial K :=
  Polynomial.X^m * (1-Polynomial.X)^(N-m) * (1-Polynomial.C t*Polynomial.X)^m

def eulerEquation {K : Type*} [Field K] (N m : ℕ) (t : K) :
    Polynomial (Polynomial K) := Polynomial.X^N-Polynomial.C (radicand N m t)

theorem exponent_one_equation {K : Type*} [Field K] (N : ℕ) (t : K) :
    eulerEquation N 1 t = ArchiveEulerScheme.eulerPolynomial N t := by
  simp [eulerEquation,radicand,ArchiveEulerScheme.eulerPolynomial,
    ArchiveEulerScheme.branchPolynomial,mul_assoc]

end
end PaperIII.Manuscript16Parameters
