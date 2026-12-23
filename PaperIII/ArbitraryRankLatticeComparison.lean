import PaperIII.Manuscript20LatticeCompletion
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Revised Lemma 6.2 candidate: arbitrary-rank characteristic polynomial
comparison for actual spanning stable lattices in the same representation.
Generalizes the existing Manuscript20LatticeCompletion lattice-basis proof,
without changing the original declarations. This is not a semisimplification
certificate: the arbitrary-rank Jordan–Hölder/Brauer–Nesbitt step is separate.
Not yet independently compiled or audited. -/
namespace PaperIII.ArbitraryRankLatticeComparison
noncomputable section
variable {n : ℕ} {R E : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E] [Module.IsTorsionFree R E]

def integralBasis (M : Submodule R (Fin n → E)) [Submodule.IsSpanningLattice E M] :
    Module.Basis (Fin n) R M :=
  haveI : Module.Finite R M := Submodule.IsLattice.finite E M
  haveI : Module.Free R M := Submodule.IsLattice.free E M
  Module.finBasisOfFinrankEq R M (by
    rw [Submodule.IsFullLattice.finrank_eq E M]
    simp)

def rationalBasis (M : Submodule R (Fin n → E)) [Submodule.IsSpanningLattice E M] :
    Module.Basis (Fin n) E (Fin n → E) :=
  (integralBasis M).extendOfIsFullLattice E

theorem rationalBasis_value (M : Submodule R (Fin n → E))
    [Submodule.IsSpanningLattice E M] (i : Fin n) :
    rationalBasis M i = (integralBasis M i : Fin n → E) :=
  Module.Basis.extendOfIsFullLattice_apply E (integralBasis M) i

variable {G : Type*} [Group G]
    (r : Representation E G (Fin n → E))
    (M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    [Submodule.IsSpanningLattice E M.toSubmodule]

def stableIntegralMatrix : G →* Matrix (Fin n) (Fin n) R where
  toFun g := LinearMap.toMatrix (integralBasis M.toSubmodule)
    (integralBasis M.toSubmodule) (M.toRepresentation g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul]

theorem stableIntegralMatrix_realizes (g : G) :
    (stableIntegralMatrix r M g).map (algebraMap R E) =
      LinearMap.toMatrix (rationalBasis M.toSubmodule) (rationalBasis M.toSubmodule) (r g) := by
  apply Matrix.ext
  intro i j
  change algebraMap R E (LinearMap.toMatrix (integralBasis M.toSubmodule)
    (integralBasis M.toSubmodule) (M.toRepresentation g) i j) = _
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  let b := integralBasis M.toSubmodule
  let c := rationalBasis M.toSubmodule
  have hsum := b.sum_repr (M.toRepresentation g (b j))
  have h : (∑ l : Fin n, (algebraMap R E (b.repr (M.toRepresentation g (b j)) l)) • c l) =
      r g (c j) := by
    calc
      _ = ∑ l : Fin n, b.repr (M.toRepresentation g (b j)) l •
          (b l : Fin n → E) := by
        apply Finset.sum_congr rfl
        intro l _
        change (algebraMap R E (b.repr (M.toRepresentation g (b j)) l)) •
          rationalBasis M.toSubmodule l = _
        rw [rationalBasis_value, IsScalarTower.algebraMap_smul] <;> rfl
      _ = (M.toRepresentation g (b j) : Fin n → E) := by
        have hh := congrArg (fun x : M.toSubmodule => (x : Fin n → E)) hsum
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using hh
      _ = r g (c j) := by
        change r g (b j : Fin n → E) = r g (rationalBasis M.toSubmodule j)
        rw [rationalBasis_value] <;> rfl
  change algebraMap R E (b.repr (M.toRepresentation g (b j)) i) =
    c.repr (r g (c j)) i
  rw [← h, Module.Basis.repr_sum_self]


theorem stable_integral_charpoly_realizes (g : G) :
    ((stableIntegralMatrix r M g).charpoly.map (algebraMap R E)) =
      (r g).charpoly := by
  rw [← Matrix.charpoly_map, stableIntegralMatrix_realizes,
    LinearMap.charpoly_toMatrix]

theorem same_rep_lattices_charpoly
    (T : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    [Submodule.IsSpanningLattice E T.toSubmodule] (g : G) :
    (stableIntegralMatrix r M g).charpoly =
      (stableIntegralMatrix r T g).charpoly := by
  have hp := (stable_integral_charpoly_realizes r M g).trans
    (stable_integral_charpoly_realizes r T g).symm
  ext i
  apply IsFractionRing.injective R E
  simpa only [Polynomial.coeff_map] using
    congrArg (fun f : Polynomial E => f.coeff i) hp

theorem same_rep_lattices_reduction_charpoly
    {k : Type*} [Field k]
    (T : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    [Submodule.IsSpanningLattice E T.toSubmodule]
    (red : R →+* k) (g : G) :
    ((stableIntegralMatrix r M g).map red).charpoly =
      ((stableIntegralMatrix r T g).map red).charpoly := by
  rw [Matrix.charpoly_map, Matrix.charpoly_map, same_rep_lattices_charpoly r M T g]

end
end PaperIII.ArbitraryRankLatticeComparison
