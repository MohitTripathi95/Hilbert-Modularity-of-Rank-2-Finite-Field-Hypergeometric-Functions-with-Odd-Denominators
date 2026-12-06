import Mathlib
/-! Determinant prerequisites for lem:oddness-edge, lem:Betti-oddness
and the unlabelled coefficient-equivariant Betti lemma, line 3640. -/
namespace PaperIII.LemmaOddness
open Matrix
theorem involution_sign {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (h : x*x = 1) : x = 1 ∨ x = -1 := by
  have hzero : (x-1)*(x+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hzero with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

theorem odd_sign_lifts {R k : Type*} [CommRing R] [IsDomain R]
    [Field k] (red : R →+* k) (x : R) (hx : x*x = 1)
    (h2 : (2:k) ≠ 0) (hred : red x = -1) : x = -1 := by
  rcases involution_sign x hx with h | h
  · rw [h,map_one] at hred
    exfalso
    apply h2
    linear_combination hred
  · exact h

theorem determinant_scalar_twist {k : Type*} [Field k]
    (c : k) (A : Matrix (Fin 2) (Fin 2) k) (hc : c*c = 1) :
    (c • A).det = A.det := by
  simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = (c*c)*(A 0 0*A 1 1-A 0 1*A 1 0) := by ring
    _ = _ := by rw [hc,one_mul]

theorem betti_swap_det {k : Type*} [Field k]
    (A : Matrix (Fin 2) (Fin 2) k)
    (h0 : A 0 0 = 0) (h1 : A 1 1 = 0) (hA : A*A = 1) :
    A.det = -1 := by
  have h := congrFun (congrFun hA 0) 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1] at h
  rw [Matrix.det_fin_two,h0,h1,zero_mul,zero_sub,h]

theorem betti_swap_basis_det {k : Type*} [Field k] :
    (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) k).det = -1 := by
  simp [Matrix.det_fin_two_of]
end PaperIII.LemmaOddness
