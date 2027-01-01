import PaperIII.AbsoluteGaloisQuotients
import PaperIII.ArithmeticContinuityAndTwists

/-! Track A: finite-quotient factorization for residual representations.
No arithmetic trace comparison is assumed in this construction. -/
namespace PaperIII.ParallelArithmetic
open AbsoluteGaloisQuotients
noncomputable section
variable {K k : Type*} [Field K] [Field k]
  [TopologicalSpace k] [DiscreteTopology k]

theorem residual_kernel_finite_normal
    (r : AbsGal K →* Matrix (Fin 2) (Fin 2) k) (hr : Continuous r) :
    ∃ j : FiniteNormal K, ∀ g, restriction K j g = 1 → r g = 1 := by
  let U : Set (AbsGal K) := r ⁻¹' ({1} : Set (Matrix (Fin 2) (Fin 2) k))
  have ho : IsOpen U := (isOpen_discrete _).preimage hr
  have h1 : (1 : AbsGal K) ∈ U := by simp [U]
  obtain ⟨j,hj⟩ := restriction_neighborhood_basis K 1 U ho h1
  refine ⟨j,?_⟩
  intro g hg
  have h := hj g (by simpa using hg)
  simpa [U] using h

theorem residual_factor_through_finite_normal
    (r : AbsGal K →* Matrix (Fin 2) (Fin 2) k) (hr : Continuous r) :
    ∃ j : FiniteNormal K,
      ∃ s : (extension K j ≃ₐ[K] extension K j) →* Matrix (Fin 2) (Fin 2) k,
        r = s.comp (restriction K j) := by
  classical
  obtain ⟨j,hj⟩ := residual_kernel_finite_normal r hr
  let q := restriction K j
  have hq := restriction_surjective K j
  have hf (x y : AbsGal K) (h : q x = q y) : r x = r y := by
    have hk : q (x⁻¹*y) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
    have he := hj (x⁻¹*y) hk
    have hx : r (x*(x⁻¹*y)) = r x := by rw [map_mul,he,mul_one]
    simpa [← mul_assoc] using hx.symm
  let f := fun z => Classical.choose (hq z)
  have hfq (z) : q (f z) = z := Classical.choose_spec (hq z)
  let s : (extension K j ≃ₐ[K] extension K j) →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun z => r (f z)
      map_one' := by
        rw [hf (f 1) 1 (by rw [hfq,map_one]),map_one]
      map_mul' := by
        intro x y
        change r (f (x*y)) = r (f x)*r (f y)
        rw [← map_mul]
        exact hf _ _ (by rw [hfq,map_mul,hfq,hfq]) }
  refine ⟨j,s,?_⟩
  ext g i l
  change r g i l = r (f (q g)) i l
  rw [hf g (f (q g)) (hfq _).symm]

end
end PaperIII.ParallelArithmetic
