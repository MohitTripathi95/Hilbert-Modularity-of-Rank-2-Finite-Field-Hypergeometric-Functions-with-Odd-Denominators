import PaperIII.LemmaMonodromy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-! Adapted selectively from the supplied AxiomProver archive,
LinearAlgebra/UnipotentBasis.lean and Monodromy/Rigidity.lean.
All operations concern actual linear endomorphisms and bases.
No geometric monodromy correspondence is assumed as a proved fact. -/
namespace PaperIII.ArchiveRigidity
open Matrix LemmaMonodromy
variable {K : Type*} [Field K]

theorem exists_basis_of_square_zero (N : Module.End K (Fin 2 → K))
    (hN : N ^ 2 = 0) (v : Fin 2 → K) (hv : N v ≠ 0) :
    ∃ b : Module.Basis (Fin 2) K (Fin 2 → K), b 0 = N v ∧ b 1 = v := by
  classical
  have hNv : N (N v) = 0 := by
    have := congrArg (fun f : Module.End K (Fin 2 → K) => f v) hN
    simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using this
  have hi : LinearIndependent K ![N v, v] := by
    apply linearIndependent_fin2.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (show v ≠ 0 from fun h => hv (by simp [h]))
    · intro a ha
      change a • v = N v at ha
      have h := congrArg N ha
      rw [map_smul, hNv] at h
      have ha0 : a = 0 := (smul_eq_zero.mp h).resolve_right hv
      exact hv (by simpa [ha0] using ha.symm)
  refine ⟨basisOfPiSpaceOfLinearIndependent hi, ?_, ?_⟩ <;>
    simp only [coe_basisOfPiSpaceOfLinearIndependent, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem exists_smul_of_square_zero {V : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V)
    (N : Module.End K V) (hN : N ^ 2 = 0) (h1 : N (b 1) = 0) :
    ∃ t : K, N (b 0) = t • b 1 := by
  have hr : b.repr (N (b 0)) 0 • b 0 + b.repr (N (b 0)) 1 • b 1 = N (b 0) := by
    simpa only [Fin.sum_univ_two] using b.sum_repr (N (b 0))
  have hs : N (N (b 0)) = 0 := by
    have := congrArg (fun f : Module.End K V => f (b 0)) hN
    simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using this
  have hm : b.repr (N (b 0)) 0 • N (b 0) = 0 := by
    simpa only [map_add, map_smul, h1, smul_zero, add_zero, hs] using congrArg N hr
  have ha : b.repr (N (b 0)) 0 = 0 := by
    have h := congrArg (fun v => b.repr v 0) hm
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero,
      Finsupp.zero_apply] at h
    exact (mul_self_eq_zero.mp h)
  exact ⟨b.repr (N (b 0)) 1, by simpa only [ha, zero_smul, zero_add] using hr.symm⟩

theorem equiv_comp_of_toMatrix_eq {V W ι : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (b' : Module.Basis ι K W)
    (A : Module.End K V) (A' : Module.End K W)
    (h : LinearMap.toMatrix b b A = LinearMap.toMatrix b' b' A') :
    (b.equiv b' (Equiv.refl _)).toLinearMap.comp A =
      A'.comp (b.equiv b' (Equiv.refl _)).toLinearMap := by
  apply (LinearMap.toMatrix b b').injective
  rw [LinearMap.toMatrix_comp b b b', LinearMap.toMatrix_comp b b' b',
    LinearMap.toMatrix_basis_equiv, one_mul, mul_one, h]

theorem exists_basis_unipotent_pair
    (A B : Module.End K (Fin 2 → K))
    (hA : (A - 1) ^ 2 = 0) (hB : (B - 1) ^ 2 = 0) (hBne : B ≠ 1)
    (hirr : ∀ v, A v = v → B v = v → v = 0) :
    ∃ (b : Module.Basis (Fin 2) K (Fin 2 → K)) (t : K),
      t ≠ 2 ∧ LinearMap.toMatrix b b A = U0 ∧ LinearMap.toMatrix b b B = U1 t := by
  have hex : ∃ w, (B - 1) w ≠ 0 := by
    by_contra! h
    apply hBne
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro w
    exact h w
  obtain ⟨w, hw⟩ := hex
  let v := (B - 1) w
  have hv : v ≠ 0 := hw
  have hBv : (B - 1) v = 0 := by
    have := congrArg (fun f : Module.End K (Fin 2 → K) => f w) hB
    simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using this
  have hAv : (A - 1) v ≠ 0 := by
    intro h
    apply hv
    exact hirr v (sub_eq_zero.mp h) (sub_eq_zero.mp hBv)
  obtain ⟨b, hb0, hb1⟩ := exists_basis_of_square_zero (A - 1) hA v hAv
  have hA0 : A (b 0) = b 0 := by
    have h := congrArg (fun f : Module.End K (Fin 2 → K) => f v) hA
    have hz : (A - 1) (b 0) = 0 := by
      rw [hb0]
      simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using h
    exact sub_eq_zero.mp hz
  have hA1 : A (b 1) = b 0 + b 1 := by
    have h : A (b 1) - b 1 = b 0 := by
      change (A - 1) (b 1) = b 0
      rw [hb1, hb0]
    exact sub_eq_iff_eq_add.mp h
  have hB1 : B (b 1) = b 1 := by
    rw [hb1]
    exact sub_eq_zero.mp hBv
  obtain ⟨t, ht⟩ := exists_smul_of_square_zero b (B - 1) hB
    (by change B (b 1) - b 1 = 0; rw [hB1, sub_self])
  have hB0 : B (b 0) = b 0 + t • b 1 := by
    change B (b 0) - b 0 = t • b 1 at ht
    exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  have ht0 : t ≠ 0 := by
    intro ht0
    apply hBne
    apply b.ext
    intro i
    fin_cases i
    · change B (b 0) = b 0
      simpa only [ht0, zero_smul, add_zero] using hB0
    · change B (b 1) = b 1
      exact hB1
  refine ⟨b, t + 2, by simpa using ht0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hA0, hA1, U0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, hB0, hB1, U1]

theorem exists_basis_unipotent_pair_trace
    (A B : Module.End K (Fin 2 → K))
    (hA : (A - 1) ^ 2 = 0) (hB : (B - 1) ^ 2 = 0) (hBne : B ≠ 1)
    (hirr : ∀ v, A v = v → B v = v → v = 0) :
    ∃ b : Module.Basis (Fin 2) K (Fin 2 → K),
      LinearMap.toMatrix b b A = U0 ∧
      LinearMap.toMatrix b b B = U1 (LinearMap.trace K (Fin 2 → K) (A * B)) := by
  obtain ⟨b, t, _, h0, h1⟩ := exists_basis_unipotent_pair A B hA hB hBne hirr
  have ht : LinearMap.trace K (Fin 2 → K) (A * B) = t := by
    rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_mul, h0, h1,
      trace_product]
  exact ⟨b, h0, ht.symm ▸ h1⟩

theorem exists_equiv_unipotent_pair
    (A B A' B' : Module.End K (Fin 2 → K))
    (hA : (A - 1) ^ 2 = 0) (hB : (B - 1) ^ 2 = 0) (hBne : B ≠ 1)
    (hirr : ∀ v, A v = v → B v = v → v = 0)
    (hA' : (A' - 1) ^ 2 = 0) (hB' : (B' - 1) ^ 2 = 0) (hBne' : B' ≠ 1)
    (hirr' : ∀ v, A' v = v → B' v = v → v = 0)
    (ht : LinearMap.trace K (Fin 2 → K) (A * B) =
      LinearMap.trace K (Fin 2 → K) (A' * B')) :
    ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      e.toLinearMap.comp A = A'.comp e.toLinearMap ∧
      e.toLinearMap.comp B = B'.comp e.toLinearMap := by
  obtain ⟨b, h0, h1⟩ := exists_basis_unipotent_pair_trace A B hA hB hBne hirr
  obtain ⟨b', h0', h1'⟩ := exists_basis_unipotent_pair_trace A' B' hA' hB' hBne' hirr'
  refine ⟨b.equiv b' (Equiv.refl _), ?_, ?_⟩
  · exact equiv_comp_of_toMatrix_eq b b' A A' (h0.trans h0'.symm)
  · apply equiv_comp_of_toMatrix_eq b b' B B'
    rw [h1, h1', ht]

theorem trace_Uinf (t : K) : (Uinf t).trace = t := by
  simp [Uinf,Matrix.trace_fin_two_of] <;> ring

theorem trace_third_eq_trace_product
    (A B C : Module.End K (Fin 2 → K))
    (hA : (A - 1) ^ 2 = 0) (hB : (B - 1) ^ 2 = 0) (hBne : B ≠ 1)
    (hirr : ∀ v, A v = v → B v = v → v = 0) (hprod : A * B * C = 1) :
    LinearMap.trace K (Fin 2 → K) C = LinearMap.trace K (Fin 2 → K) (A * B) := by
  obtain ⟨b, h0, h1⟩ := exists_basis_unipotent_pair_trace A B hA hB hBne hirr
  let t := LinearMap.trace K (Fin 2 → K) (A * B)
  have hc : LinearMap.toMatrix b b C = Uinf t := by
    have h := congrArg (LinearMap.toMatrix b b) hprod
    have hprod' : U0 * U1 t * LinearMap.toMatrix b b C = 1 := by
      simpa only [LinearMap.toMatrix_mul, LinearMap.toMatrix_one, h0, h1, t] using h
    have hstd := triple_product t
    have hu : IsUnit ((U0 : Matrix (Fin 2) (Fin 2) K)*U1 t).det := by
      rw [Matrix.det_mul,(triple_det t).1,(triple_det t).2.1,mul_one]
      exact isUnit_one
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => (U0*U1 t)⁻¹*M)
      (hprod'.trans hstd.symm)
    simpa only [← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul] using he
  rw [LinearMap.trace_eq_matrix_trace K b, hc, trace_Uinf]
  rfl

end PaperIII.ArchiveRigidity
