import PaperIII.FinalOddness
import PaperIII.FrobeniusComparison

/-! Lemma 20: two stable lattices in isomorphic characteristic-zero
representations have identical integral and residual characteristic
polynomials, including residual characteristic two. No division by
the residue characteristic or by the hypergeometric denominator. -/
namespace PaperIII.IntegralLatticeComparison
open Matrix
noncomputable section
variable {R L k G : Type*} [CommRing R] [Field L] [Field k] [Group G]

theorem trace_conjugation (A P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) : (P*A*P⁻¹).trace = A.trace := by
  rw [Matrix.trace_mul_comm,← mul_assoc,Matrix.nonsing_inv_mul P hP,one_mul]

theorem integral_charpoly_eq (inc : R →+* L) (hi : Function.Injective inc)
    (A B : Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : A.map inc = P*(B.map inc)*P⁻¹) :
    A.charpoly = B.charpoly := by
  have htr : inc A.trace = inc B.trace := by
    have he := congrArg Matrix.trace h
    rw [trace_conjugation _ _ hP] at he
    simpa only [Matrix.trace_fin_two,Matrix.map_apply,map_add] using he
  have hdet : inc A.det = inc B.det := by
    have he := congrArg Matrix.det h
    rw [PriorityOddness.determinant_conjugate_eq _ _ hP] at he
    simpa only [Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul] using he
  letI : Nontrivial R := ⟨⟨0,1,fun e => zero_ne_one (by simpa only [map_zero,map_one] using congrArg inc e)⟩⟩
  rw [Matrix.charpoly_fin_two,Matrix.charpoly_fin_two,hi htr,hi hdet]

theorem common_lattice_reduction_charpoly
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹) :
    ∀ g, ((r g).map red).charpoly = ((s g).map red).charpoly := by
  intro g
  rw [Matrix.charpoly_map,Matrix.charpoly_map,integral_charpoly_eq inc hi _ _ P hP (h g)]

theorem enlarged_lattice_reduction_charpoly
    {R' k' : Type*} [CommRing R'] [Field k']
    (inc : R →+* L) (hi : Function.Injective inc)
    (red' : R' →+* k') (j : R →+* R')
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹) :
    ∀ g, (((r g).map j).map red').charpoly = (((s g).map j).map red').charpoly := by
  intro g
  simp only [Matrix.charpoly_map]
  rw [integral_charpoly_eq inc hi _ _ P hP (h g)]

/-- A common finite quotient of the two actual reduced actions.
The image is a finite subgroup of the product of the matrix unit
groups; the abstract factorization through the image needs no
continuity or cardinal bound. -/
def jointRepresentation (r s : G →* (Matrix (Fin 2) (Fin 2) k)ˣ) :
    G →* ((Matrix (Fin 2) (Fin 2) k)ˣ × (Matrix (Fin 2) (Fin 2) k)ˣ) where
  toFun g := (r g,s g)
  map_one' := by simp
  map_mul' g h := by simp

theorem joint_image_finite [Finite k]
    (r s : G →* (Matrix (Fin 2) (Fin 2) k)ˣ) :
    Finite (jointRepresentation r s).range := inferInstance

end
end PaperIII.IntegralLatticeComparison
