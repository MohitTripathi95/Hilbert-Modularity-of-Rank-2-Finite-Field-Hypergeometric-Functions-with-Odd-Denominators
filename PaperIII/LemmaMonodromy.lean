import Mathlib
/-! Algebraic prerequisites for lem:admissibletriple, lem:genericresidual,
lem:unipotent-frobenius and lem:labelled-geometric-source. Formulas
adapted from AxiomProver Monodromy/Matrices.lean. -/
namespace PaperIII.LemmaMonodromy
open Matrix Polynomial
variable {R : Type*} [CommRing R]
def U0 : Matrix (Fin 2) (Fin 2) R := !![1,1;0,1]
def U1 (t : R) : Matrix (Fin 2) (Fin 2) R := !![1,0;t-2,1]
def Uinf (t : R) : Matrix (Fin 2) (Fin 2) R := !![1,-1;2-t,t-1]

theorem triple_det (t : R) : (U0 : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
    (U1 t).det = 1 ∧ (Uinf t).det = 1 := by
  simp [U0,U1,Uinf,Matrix.det_fin_two_of] <;> ring

theorem triple_product (t : R) : U0 * U1 t * Uinf t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0,U1,Uinf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem trace_product (t : R) : (U0 * U1 t).trace = t := by
  simp [U0,U1,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem infinity_charpoly [Nontrivial R] (t : R) :
    (Uinf t).charpoly = X^2 - C t * X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : (Uinf t).trace = t := by simp [Uinf,Matrix.trace_fin_two_of] <;> ring
  rw [htr,(triple_det t).2.2,C_1]

theorem unipotent_U0 [Nontrivial R] :
    (U0 : Matrix (Fin 2) (Fin 2) R) ≠ 1 ∧ (U0 - 1 : Matrix (Fin 2) (Fin 2) R)^2 = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [U0] at this
  · rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U0,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem unipotent_U1 (t : R) (ht : t ≠ 2) : U1 t ≠ 1 ∧ (U1 t - 1)^2 = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [U1] at this
    exact ht (sub_eq_zero.1 this)
  · rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U1,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem coefficient_map {S : Type*} [CommRing S] (f : R →+* S) (t : R) :
    (U0 : Matrix (Fin 2) (Fin 2) R).map f = U0 ∧
    (U1 t).map f = U1 (f t) ∧ (Uinf t).map f = Uinf (f t) := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U0,U1,Uinf,map_ofNat]

variable {K : Type*} [Field K]
theorem no_common_eigenvector (t : K) (ht : t ≠ 2) (v : Fin 2 → K) (hv : v ≠ 0)
    (a b : K) (ha : U0 *ᵥ v = a • v) (hb : U1 t *ᵥ v = b • v) : False := by
  have ha0 := congrFun ha 0
  have ha1 := congrFun ha 1
  have hb1 := congrFun hb 1
  simp [U0,U1,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at ha0 ha1 hb1
  have hv1 : v 1 = 0 := by
    by_contra hne
    have : a = 1 := by
      have : (a-1)*v 1 = 0 := by linear_combination -ha1
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hne
    subst a
    exact hne (by linear_combination ha0)
  have hv0 : v 0 ≠ 0 := by
    intro h0; apply hv; ext i; fin_cases i <;> simp [h0,hv1]
  rw [hv1] at hb1
  have : (t-2)*v 0 = 0 := by linear_combination hb1
  rcases mul_eq_zero.1 this with h | h
  · exact ht (sub_eq_zero.1 h)
  · exact hv0 h

end PaperIII.LemmaMonodromy
