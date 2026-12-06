import PaperIII.LemmaOddness

/-! Source lemma 71, lem:Betti-oddness, lines 3559–3588.
The actual basis is constructed from the Hodge decomposition and the
involution, rather than assuming its swap matrix. The comparison uses
the common rational Betti matrix and determinant transport by field
embeddings. The hypotheses are the manuscript's comparison hypotheses,
not a construction of a motive. -/
namespace PaperIII.PriorityBetti
open Matrix
noncomputable section
variable {K : Type*} [Field K]

theorem hodge_swap_basis
    (F : Module.End K (Fin 2 → K)) (hF : F*F = 1)
    (P Q : Submodule K (Fin 2 → K)) (hPQ : Disjoint P Q)
    (hSwap : ∀ v ∈ P, F v ∈ Q) (u : Fin 2 → K) (hu : u ∈ P) (hne : u ≠ 0) :
    ∃ b : Module.Basis (Fin 2) K (Fin 2 → K),
      b 0 = u ∧ b 1 = F u ∧
      LinearMap.toMatrix b b F = !![0,1;1,0] := by
  classical
  have hFu : F (F u) = u := by
    have h := congrArg (fun f : Module.End K (Fin 2 → K) => f u) hF
    simpa only [Module.End.mul_apply,Module.End.one_apply] using h
  have hFne : F u ≠ 0 := by
    intro h
    rw [h,map_zero] at hFu
    exact hne hFu.symm
  have hLin : LinearIndependent K ![u,F u] := by
    apply linearIndependent_fin2.mpr
    refine ⟨?_,?_⟩
    · simpa only [Matrix.cons_val_one,Matrix.cons_val_fin_one] using hFne
    · intro a ha
      change a • F u = u at ha
      have hQ : u ∈ Q := ha ▸ Q.smul_mem a (hSwap u hu)
      have hbot : u ∈ (⊥ : Submodule K (Fin 2 → K)) := by
        rw [← hPQ.eq_bot]
        exact ⟨hu,hQ⟩
      exact hne (by simpa using hbot)
  let b := basisOfPiSpaceOfLinearIndependent hLin
  have hb0 : b 0 = u := by simp [b,coe_basisOfPiSpaceOfLinearIndependent]
  have hb1 : b 1 = F u := by simp [b,coe_basisOfPiSpaceOfLinearIndependent]
  refine ⟨b,hb0,hb1,?_⟩
  have h0 : F (b 0) = b 1 := by rw [hb0,hb1]
  have h1 : F (b 1) = b 0 := by rw [hb1,hb0,hFu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply,h0,h1]

theorem hodge_involution_det
    (F : Module.End K (Fin 2 → K)) (hF : F*F = 1)
    (P Q : Submodule K (Fin 2 → K)) (hPQ : Disjoint P Q)
    (hSwap : ∀ v ∈ P, F v ∈ Q) (u : Fin 2 → K) (hu : u ∈ P) (hne : u ≠ 0) :
    LinearMap.det F = -1 := by
  obtain ⟨b,_,_,hb⟩ := hodge_swap_basis F hF P Q hPQ hSwap u hu hne
  rw [← LinearMap.det_toMatrix b,hb]
  exact LemmaOddness.betti_swap_basis_det

/-- Exact determinant transport across a common rational Betti matrix.
The field embeddings model complexification and the l-adic comparison. -/
theorem betti_etale_sign_transport {C L : Type*} [Field C] [Field L]
    (ic : ℚ →+* C) (il : ℚ →+* L) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (h : (B.map ic).det = -1) : (B.map il).det = -1 := by
  have hc : (B.map ic).det = ic B.det := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
  have hl : (B.map il).det = il B.det := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
  rw [hc] at h
  rw [hl]
  have hB : B.det = -1 := ic.injective (by simpa only [map_neg,map_one] using h)
  rw [hB,map_neg,map_one]

theorem betti_oddness_realization
    {C L : Type*} [Field C] [Field L]
    (ic : ℚ →+* C) (il : ℚ →+* L) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (F : Module.End C (Fin 2 → C)) (b : Module.Basis (Fin 2) C (Fin 2 → C))
    (hcomp : LinearMap.toMatrix b b F = B.map ic)
    (hF : F*F = 1) (P Q : Submodule C (Fin 2 → C)) (hPQ : Disjoint P Q)
    (hSwap : ∀ v ∈ P, F v ∈ Q) (u : Fin 2 → C) (hu : u ∈ P) (hne : u ≠ 0) :
    (B.map il).det = -1 := by
  apply betti_etale_sign_transport ic il B
  rw [← hcomp,LinearMap.det_toMatrix]
  exact hodge_involution_det F hF P Q hPQ hSwap u hu hne

end
end PaperIII.PriorityBetti
