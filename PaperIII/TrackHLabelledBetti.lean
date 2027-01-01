import PaperIII.Manuscript71
/-! Extend the Betti determinant transport from rational matrices to
arbitrary common labelled coefficient fields and embeddings. Actual
geometric comparison and coefficient-equivariant realization are open. -/
namespace PaperIII.TrackHLabelledBetti
open Matrix
noncomputable section
variable {E C L I : Type*} [Field E] [Field C] [Field L]

theorem labelled_sign_transport (ic : E →+* C) (il : E →+* L)
    (B : Matrix (Fin 2) (Fin 2) E) (h : (B.map ic).det = -1) :
    (B.map il).det = -1 := by
  have hc : (B.map ic).det = ic B.det := by
    simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
  have hl : (B.map il).det = il B.det := by
    simp only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
  rw [hc] at h
  rw [hl]
  have hB : B.det = -1 := ic.injective (by simpa only [map_neg,map_one] using h)
  rw [hB,map_neg,map_one]

theorem labelled_hodge_comparison (ic : E →+* C) (il : E →+* L)
    (B : Matrix (Fin 2) (Fin 2) E) (S : Matrix (Fin 2) (Fin 2) L)
    (hS : IsUnit S.det) (F : Module.End C (Fin 2 → C))
    (b : Module.Basis (Fin 2) C (Fin 2 → C))
    (hcomp : LinearMap.toMatrix b b F = B.map ic)
    (hF : F*F = 1) (P Q : Submodule C (Fin 2 → C)) (hPQ : Disjoint P Q)
    (hSwap : ∀ v ∈ P, F v ∈ Q) (u : Fin 2 → C) (hu : u ∈ P) (hne : u ≠ 0) :
    (S * B.map il * S⁻¹).det = -1 := by
  rw [PriorityOddness.determinant_conjugate_eq _ _ hS]
  apply labelled_sign_transport ic il B
  rw [← hcomp,LinearMap.det_toMatrix]
  exact PriorityBetti.hodge_involution_det F hF P Q hPQ hSwap u hu hne

end
end PaperIII.TrackHLabelledBetti
