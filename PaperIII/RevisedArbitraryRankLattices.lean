import PaperIII.IntegralLatticeComparison
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Revised Lemma 6.2, arbitrary matrix rank. The characteristic
polynomial comparison and common finite image hold without a rank-two
assumption or division by the residue characteristic. The arbitrary-rank
modular Brauer--Nesbitt and actual stable integral bases remain separate. -/
namespace PaperIII.RevisedArbitraryRankLattices
open Matrix Polynomial
noncomputable section
variable {R L k G n : Type*} [CommRing R] [Field L] [Field k] [Group G]
  [Fintype n] [DecidableEq n]

theorem integral_charpoly_arbitrary (inc : R →+* L) (hi : Function.Injective inc)
    (A B : Matrix n n R) (P : Matrix n n L) (hP : IsUnit P.det)
    (h : A.map inc = P * B.map inc * P⁻¹) :
    A.charpoly = B.charpoly := by
  have h' : (A.map inc).charpoly = (B.map inc).charpoly := by
    rw [h,Matrix.charpoly_mul_comm,← mul_assoc,Matrix.nonsing_inv_mul P hP,one_mul]
  rw [Matrix.charpoly_map,Matrix.charpoly_map] at h'
  apply Polynomial.ext
  intro i
  apply hi
  simpa only [Polynomial.coeff_map] using congrArg (fun p : L[X] => p.coeff i) h'

theorem residual_charpoly_arbitrary (inc : R →+* L) (hi : Function.Injective inc)
    (red : R →+* k) (r s : G →* Matrix n n R) (P : Matrix n n L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹) :
    ∀ g, ((r g).map red).charpoly = ((s g).map red).charpoly := by
  intro g
  rw [Matrix.charpoly_map,Matrix.charpoly_map,
    integral_charpoly_arbitrary inc hi _ _ P hP (h g)]

theorem residual_charpoly_arbitrary_enlarged {R' k' : Type*} [CommRing R'] [Field k']
    (inc : R →+* L) (hi : Function.Injective inc) (j : R →+* R') (red : R' →+* k')
    (r s : G →* Matrix n n R) (P : Matrix n n L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹) :
    ∀ g, (((r g).map j).map red).charpoly = (((s g).map j).map red).charpoly := by
  intro g
  simp only [Matrix.charpoly_map]
  rw [integral_charpoly_arbitrary inc hi _ _ P hP (h g)]

def jointResidualAction (r s : G →* (Matrix n n k)ˣ) :
    G →* ((Matrix n n k)ˣ × (Matrix n n k)ˣ) where
  toFun g := (r g,s g)
  map_one' := by simp
  map_mul' g h := by simp

theorem finite_joint_residual_action [Finite k] (r s : G →* (Matrix n n k)ˣ) :
    Finite (jointResidualAction r s).range := inferInstance

end
end PaperIII.RevisedArbitraryRankLattices
