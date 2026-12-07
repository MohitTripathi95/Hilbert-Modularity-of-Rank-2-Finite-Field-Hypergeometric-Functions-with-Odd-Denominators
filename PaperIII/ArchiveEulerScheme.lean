import PaperIII.GPRVInversionChart
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! Track F: port the Eisenstein argument of the supplied archive
Hypergeometric/EulerCover/Integrality.lean to the actual symmetric
m=1 Euler equation. Construct its actual quotient ring and open scheme.
Exponent transport, proper models and cohomological realization are
separate proof obligations. -/
namespace PaperIII.ArchiveEulerScheme
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type*} [Field K]

def branchPolynomial (N : ℕ) (t : K) : K[X] :=
  X * ((1-X)^(N-1)*(1-C t*X))

theorem branch_coeff_one (N : ℕ) (t : K) :
    (branchPolynomial N t).coeff 1 = 1 := by
  rw [branchPolynomial,coeff_X_mul]
  simp [coeff_zero_eq_eval_zero]

def eulerPolynomial (N : ℕ) (t : K) : (K[X])[X] :=
  X^N-C (branchPolynomial N t)

theorem euler_monic (N : ℕ) (t : K) (hN : N ≠ 0) :
    (eulerPolynomial N t).Monic := monic_X_pow_sub_C _ hN

theorem euler_eisenstein (N : ℕ) (t : K) (hN : N ≠ 0) :
    (eulerPolynomial N t).IsEisensteinAt (Ideal.span {(X : K[X])}) := by
  have hdeg : (eulerPolynomial N t).natDegree = N := natDegree_X_pow_sub_C
  have hc0 : (eulerPolynomial N t).coeff 0 = -branchPolynomial N t := by
    simp [eulerPolynomial,coeff_X_pow,Ne.symm hN]
  refine ⟨?_,?_,?_⟩
  · rw [(euler_monic N t hN).leadingCoeff,Ideal.mem_span_singleton]
    simp [X_dvd_iff]
  · intro n hn
    rw [hdeg] at hn
    by_cases hn0 : n = 0
    · subst n
      rw [Ideal.mem_span_singleton,hc0]
      exact dvd_neg.mpr ⟨_,rfl⟩
    · have hnN : n ≠ N := by omega
      have hc : (eulerPolynomial N t).coeff n = 0 := by
        simp [eulerPolynomial,coeff_X_pow,coeff_C,hn0,hnN]
      simp [hc]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    intro hdvd
    have hdiv : (X : K[X])^2 ∣ branchPolynomial N t := by
      simpa only [hc0,dvd_neg] using hdvd
    have hc := (X_pow_dvd_iff.mp hdiv) 1 (by norm_num)
    rw [branch_coeff_one] at hc
    exact one_ne_zero hc

theorem euler_irreducible (N : ℕ) (t : K) (hN : N ≠ 0) :
    Irreducible (eulerPolynomial N t) := by
  have hp : (Ideal.span {(X : K[X])}).IsPrime :=
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero : (X:K[X]) ≠ 0)).mpr
      Polynomial.irreducible_X.prime
  exact (euler_eisenstein N t hN).irreducible hp (euler_monic N t hN).isPrimitive
    (by rw [show (eulerPolynomial N t).natDegree = N from natDegree_X_pow_sub_C]; omega)

abbrev RootRing (N : ℕ) (t : K) := AdjoinRoot (eulerPolynomial N t)

theorem root_ring_domain (N : ℕ) (t : K) (hN : N ≠ 0) :
    IsDomain (RootRing N t) := by
  let hprime : (Ideal.span {eulerPolynomial N t}).IsPrime :=
    (Ideal.span_singleton_prime (euler_monic N t hN).ne_zero).mpr
      (euler_irreducible N t hN).prime
  have := hprime
  change IsDomain ((K[X])[X] ⧸ Ideal.span {eulerPolynomial N t})
  infer_instance

def branchProduct (t : K) : K[X] := X*(1-X)*(1-C t*X)

abbrev openRootRing (N : ℕ) (t : K) :=
  Localization.Away (algebraMap K[X] (RootRing N t) (branchProduct t))

def affineScheme (N : ℕ) (t : K) : Scheme :=
  Spec (CommRingCat.of (RootRing N t))

def branchFreeScheme (N : ℕ) (t : K) : Scheme :=
  Spec (CommRingCat.of (openRootRing N t))

def affineStructureMap (N : ℕ) (t : K) :
    affineScheme N t ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (RootRing N t)))

theorem root_equation (N : ℕ) (t : K) :
    (AdjoinRoot.root (eulerPolynomial N t))^N =
      algebraMap K[X] (RootRing N t) (branchPolynomial N t) :=
by
  have h : (AdjoinRoot.root (eulerPolynomial N t))^N -
      algebraMap K[X] (RootRing N t) (branchPolynomial N t) = 0 := by
    calc
      _ = (X^N-C (branchPolynomial N t)).eval₂
          (AdjoinRoot.of (eulerPolynomial N t)) (AdjoinRoot.root (eulerPolynomial N t)) := by
        simp [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,AdjoinRoot.algebraMap_eq]
      _ = 0 := AdjoinRoot.eval₂_root _
  exact sub_eq_zero.mp h

end
end PaperIII.ArchiveEulerScheme
