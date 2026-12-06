import PaperIII.SemilinearFixedBasis
import PaperIII.FiniteTraceDescent
import Mathlib

/-! Independent cyclic semilinear normalization. The scalar correction
is proved by iterating the actual semilinear map. The construction of
the intertwiner and Schur identification of its d-th power are
separate from this normalization calculation. -/
namespace PaperIII.CyclicSemilinear
open Function
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V]

def twistedProduct (sigma : L ≃ₐ[K] L) (b : L) (n : ℕ) : L :=
  ∏ i ∈ Finset.range n, (sigma^i) b

theorem twistedProduct_succ (sigma : L ≃ₐ[K] L) (b : L) (n : ℕ) :
    twistedProduct sigma b (n+1) = twistedProduct sigma b n * (sigma^n) b := by
  simp [twistedProduct,Finset.prod_range_succ]

theorem semilinear_iterate (sigma : L ≃ₐ[K] L) (T : V →+ V)
    (hT : ∀ c v, T (c • v) = sigma c • T v) (n : ℕ) (c : L) (v : V) :
    (T^[n]) (c • v) = (sigma^n) c • (T^[n]) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hT,pow_succ']
    rfl

theorem scaled_iterate (sigma : L ≃ₐ[K] L) (T : V →+ V)
    (hT : ∀ c v, T (c • v) = sigma c • T v) (b : L) (n : ℕ) (v : V) :
    ((fun w => b • T w)^[n]) v = twistedProduct sigma b n • (T^[n]) v := by
  induction n generalizing v with
  | zero => simp [twistedProduct]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,semilinear_iterate sigma T hT,smul_smul,
      twistedProduct_succ,Function.iterate_succ_apply]

theorem normalized_iterate (sigma : L ≃ₐ[K] L) (T : V →+ V)
    (hT : ∀ c v, T (c • v) = sigma c • T v)
    (b a : L) (d : ℕ) (hpower : ∀ v, (T^[d]) v = a • v)
    (hnorm : twistedProduct sigma b d * a = 1) :
    ∀ v, ((fun w => b • T w)^[d]) v = v := by
  intro v
  rw [scaled_iterate sigma T hT,hpower,smul_smul,hnorm,one_smul]

theorem frobenius_twistedProduct_norm [Fintype L] [Fintype K]
    (b : L) :
    twistedProduct (FiniteField.frobeniusAlgEquivOfAlgebraic K L) b
      (Module.finrank K L) = algebraMap K L (Algebra.norm K b) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms]
  symm
  rw [← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).prod_comp]
  unfold twistedProduct
  exact Fin.prod_univ_eq_prod_range (fun i => (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ i) b) (Module.finrank K L)

theorem finite_norm_normalization [Fintype L] [Fintype K]
    (T : V →+ V)
    (hT : ∀ c v, T (c • v) = FiniteField.frobeniusAlgEquivOfAlgebraic K L c • T v)
    (a : Kˣ)
    (hpower : ∀ v, (T^[Module.finrank K L]) v = algebraMap K L (a : K) • v) :
    ∃ b : Lˣ, ∀ v, ((fun w => (b : L) • T w)^[Module.finrank K L]) v = v := by
  obtain ⟨b,hb⟩ := FiniteTraceDescent.finite_norm_correction (k := K) (L := L) a
  refine ⟨b,normalized_iterate _ T hT _ _ _ hpower ?_⟩
  rw [frobenius_twistedProduct_norm]
  have h := congrArg Units.val hb
  change Algebra.norm K (b : L) = ((a⁻¹ : Kˣ) : K) at h
  rw [h,← map_mul]
  simp

end
end PaperIII.CyclicSemilinear
