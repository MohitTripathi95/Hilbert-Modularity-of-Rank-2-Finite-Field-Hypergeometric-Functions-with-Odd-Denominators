import PaperIII.Manuscript20LatticeCompletion
import PaperIII.RevisedArbitraryRankLattices
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Candidate for revised Lemma 6.2: arbitrary-rank generalization of
the verified rank-two lattice basis proof from Manuscript20LatticeCompletion
and StableLatticeAssembly. Actual stable integral matrices and comparison.
Not a semisimplification certificate. -/
namespace PaperIII.RevisedStableLatticeBases
noncomputable section

section MatrixBasis
variable {n : ℕ} {G : Type*} [Group G]
def basisMatrix {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : Module.Basis (Fin n) A V) (r : Representation A G V) :
    G →* Matrix (Fin n) (Fin n) A where
  toFun g := LinearMap.toMatrix b b (r g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul,LinearMap.toMatrix_mul]

/-- Integral matrices of the restricted action on an actual stable
submodule equipped with a basis. -/
def stableSubmoduleMatrix {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (r : Representation A G V) (U : Subrepresentation r)
    (b : Module.Basis (Fin n) A U.toSubmodule) :
    G →* Matrix (Fin n) (Fin n) A :=
  basisMatrix b U.toRepresentation

theorem stable_submodule_matrix_entry {A V : Type*} [CommRing A]
    [AddCommGroup V] [Module A V]
    (r : Representation A G V) (U : Subrepresentation r)
    (b : Module.Basis (Fin n) A U.toSubmodule) (g : G) (i j : Fin n) :
    stableSubmoduleMatrix r U b g i j = b.repr (U.toRepresentation g (b j)) i := by
  simp [stableSubmoduleMatrix,basisMatrix,LinearMap.toMatrix_apply]


end MatrixBasis

section Lattice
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

def stableIntegralMatrix : G →* Matrix (Fin n) (Fin n) R :=
  stableSubmoduleMatrix (ArchiveCoefficientLattices.restrictRep (R := R) r)
    M (integralBasis M.toSubmodule)

theorem stableIntegralMatrix_realizes (g : G) :
    (stableIntegralMatrix r M g).map (algebraMap R E) =
      LinearMap.toMatrix (rationalBasis M.toSubmodule) (rationalBasis M.toSubmodule) (r g) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,stableIntegralMatrix,stable_submodule_matrix_entry,
    LinearMap.toMatrix_apply]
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

/-- Equal residual characteristic polynomials for two actual full stable
lattices in the same arbitrary-rank representation. No conjugating matrix
is an extra input; semisimplification independence remains separate. -/
theorem actual_stable_lattices_residual_charpoly
    {k : Type*} [Field k] (red : R →+* k)
    (r : Representation E G (Fin n → E))
    (M N : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    [Submodule.IsSpanningLattice E M.toSubmodule]
    [Submodule.IsSpanningLattice E N.toSubmodule] (g : G) :
    ((stableIntegralMatrix r M g).map red).charpoly =
      ((stableIntegralMatrix r N g).map red).charpoly := by
  have he : ((stableIntegralMatrix r M g).map (algebraMap R E)).charpoly =
      ((stableIntegralMatrix r N g).map (algebraMap R E)).charpoly := by
    rw [stableIntegralMatrix_realizes, stableIntegralMatrix_realizes,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at he
  have h : (stableIntegralMatrix r M g).charpoly =
      (stableIntegralMatrix r N g).charpoly := by
    apply Polynomial.ext
    intro i
    apply IsFractionRing.injective R E
    simpa only [Polynomial.coeff_map] using congrArg (fun p : Polynomial E => p.coeff i) he
  rw [Matrix.charpoly_map, Matrix.charpoly_map, h]

end Lattice
end
end PaperIII.RevisedStableLatticeBases
