import PaperIII.LevelFiveChartOverlap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Laurent coefficient computation for the odd summand of the
two-chart level-five structure-sheaf Cech complex. The transition
ordinate has weight three, as proved by flip_ordinate. The quotient
below has precisely exponents -1 and -2. Identification of the actual
scheme Cech cohomology and its equality with sheaf cohomology remain
separate obligations. -/
namespace PaperIII.LevelFiveLaurentGenus
open LaurentPolynomial
noncomputable section
variable (K : Type*) [Field K]
set_option maxHeartbeats 3000000

def positivePart : Submodule K (LaurentPolynomial K) where
  carrier := {f | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb n hn
    change a.coeff n + b.coeff n = 0
    rw [ha n hn,hb n hn,add_zero]
  smul_mem' := by
    intro a b hb n hn
    change a • b.coeff n = 0
    rw [hb n hn,smul_zero]

def negativeTail : Submodule K (LaurentPolynomial K) where
  carrier := {f | ∀ n : ℤ, -3 < n → f.coeff n = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb n hn
    change a.coeff n + b.coeff n = 0
    rw [ha n hn,hb n hn,add_zero]
  smul_mem' := by
    intro a b hb n hn
    change a • b.coeff n = 0
    rw [hb n hn,smul_zero]

theorem affine_polynomial_image (f : LaurentPolynomial K) :
    f ∈ positivePart K ↔ ∃ p : Polynomial K, p.toLaurent = f := by
  constructor
  · intro hf
    refine ⟨trunc f,?_⟩
    apply AddMonoidAlgebra.coeff_injective
    have hs : (↑f.coeff.support : Set ℤ) ⊆ Set.range (Int.ofNat : ℕ → ℤ) := by
      intro n hn
      have hne : f.coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
      have hp : 0 ≤ n := by
        by_contra h
        exact hne (hf n (by omega))
      exact ⟨n.toNat, Int.toNat_of_nonneg hp⟩
    change Finsupp.mapDomain (Int.ofNat : ℕ → ℤ)
      (Finsupp.comapDomain Int.ofNat f.coeff Nat.cast_injective.injOn) = f.coeff
    exact Finsupp.mapDomain_comapDomain (Int.ofNat : ℕ → ℤ) Nat.cast_injective f.coeff hs
  · rintro ⟨p,rfl⟩ n hn
    by_contra he
    have hm : n ∈ p.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr he
    rw [support_coeff_toLaurent] at hm
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hm
    change (k:ℤ) = n at hk
    omega

theorem infinity_polynomial_image (f : LaurentPolynomial K) :
    f ∈ negativeTail K ↔ ∃ p : Polynomial K, invert p.toLaurent * T (-3) = f := by
  constructor
  · intro hf
    let a : LaurentPolynomial K := invert (f * T 3)
    have ha : a ∈ positivePart K := by
      intro n hn
      change (invert (f * T 3)).coeff n = 0
      simp only [invert_apply,T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one]
      exact hf _ (by omega)
    obtain ⟨p,hp⟩ := (affine_polynomial_image K a).mp ha
    refine ⟨p,?_⟩
    rw [hp]
    change invert (invert (f * T 3)) * T (-3) = f
    rw [involutive_invert (f * T 3),mul_T_assoc,
      show (3:ℤ) + (-3) = 0 by decide,T_zero,mul_one]
  · rintro ⟨p,rfl⟩ n hn
    simp only [T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,invert_apply]
    exact (affine_polynomial_image K p.toLaurent).mpr ⟨p,rfl⟩ _ (by omega)

def twoCoefficients : LaurentPolynomial K →ₗ[K] (K × K) where
  toFun f := (f.coeff (-1),f.coeff (-2))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem twoCoefficients_surjective : Function.Surjective (twoCoefficients K) := by
  rintro ⟨a,b⟩
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.single (-1:ℤ) a + Finsupp.single (-2:ℤ) b),?_⟩
  apply Prod.ext
  · change (Finsupp.single (-1:ℤ) a + Finsupp.single (-2:ℤ) b) (-1) = a
    simp [Finsupp.single_apply]
  · change (Finsupp.single (-1:ℤ) a + Finsupp.single (-2:ℤ) b) (-2) = b
    simp [Finsupp.single_apply]

theorem kernel_is_two_chart_sum :
    LinearMap.ker (twoCoefficients K) = positivePart K ⊔ negativeTail K := by
  ext f
  constructor
  · intro hf
    have he : twoCoefficients K f = 0 := LinearMap.mem_ker.mp hf
    have h1 : f.coeff (-1) = 0 := congrArg Prod.fst he
    have h2 : f.coeff (-2) = 0 := congrArg Prod.snd he
    let a : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n : ℤ => 0 ≤ n))
    let b : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n : ℤ => n ≤ -3))
    have ha : a ∈ positivePart K := by
      intro n hn
      change (f.coeff.filter (fun n : ℤ => 0 ≤ n)) n = 0
      simp [Finsupp.filter_apply,show ¬ 0 ≤ n by omega]
    have hb : b ∈ negativeTail K := by
      intro n hn
      change (f.coeff.filter (fun n : ℤ => n ≤ -3)) n = 0
      simp [Finsupp.filter_apply,show ¬ n ≤ -3 by omega]
    refine Submodule.mem_sup.mpr ⟨a,ha,b,hb,?_⟩
    apply LaurentPolynomial.ext
    intro n
    change (f.coeff.filter (fun n : ℤ => 0 ≤ n)) n +
      (f.coeff.filter (fun n : ℤ => n ≤ -3)) n = f.coeff n
    simp only [Finsupp.filter_apply]
    by_cases hpos : 0 ≤ n
    · simp [hpos,show ¬ n ≤ -3 by omega]
    · by_cases hneg : n ≤ -3
      · simp [hpos,hneg]
      · have hn : n = -1 ∨ n = -2 := by omega
        rcases hn with rfl | rfl <;> simp [hpos,hneg,h1,h2]
  · intro hf
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · change a.coeff (-1) + b.coeff (-1) = 0
      rw [ha (-1) (by decide),hb (-1) (by decide),add_zero]
    · change a.coeff (-2) + b.coeff (-2) = 0
      rw [ha (-2) (by decide),hb (-2) (by decide),add_zero]

def oddCechQuotientEquiv :
    (LaurentPolynomial K ⧸ (positivePart K ⊔ negativeTail K)) ≃ₗ[K] (K × K) := by
  rw [← kernel_is_two_chart_sum K]
  exact (twoCoefficients K).quotKerEquivOfSurjective (twoCoefficients_surjective K)

theorem oddCechQuotient_finrank :
    Module.finrank K (LaurentPolynomial K ⧸ (positivePart K ⊔ negativeTail K)) = 2 := by
  rw [(oddCechQuotientEquiv K).finrank_eq]
  simp

end
end PaperIII.LevelFiveLaurentGenus
