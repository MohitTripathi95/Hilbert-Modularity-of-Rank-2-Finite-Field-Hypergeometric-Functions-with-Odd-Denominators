import PaperIII.ArchiveEulerScheme
import PaperIII.ArchiveProEtale
import PaperIII.ArchiveCohomologyCoefficients
import PaperIII.ArchivePrimitiveProjectors

/-! Actual integral and rational pro-étale cohomology of the constructed
branch-free Euler scheme. The remaining deck action and comparison with
the smooth proper primitive character factor must not be conflated with
these constructions. -/
namespace PaperIII.ArchiveEulerCohomology
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
noncomputable section
variable {K : Type*} [Field K] (N : ℕ) (t : K) (ell : ℕ) [Fact ell.Prime]

abbrev EulerIntegralH (n : ℕ) :=
  (ArchiveEulerScheme.branchFreeScheme N t).EllAdicCohomology ell n

abbrev EulerRationalH (n : ℕ) :=
  (ArchiveEulerScheme.branchFreeScheme N t).RationalEllAdicCohomology ell n

theorem EulerIntegralH_scalar (n : ℕ) (a : ℤ_[ell]) (v : EulerIntegralH N t ell n) :
    a • v = (ArchiveEulerScheme.branchFreeScheme N t).ellAdicCohomologyScalar ell n a v := rfl

abbrev EulerCoefficientH (L : Type*) [Field L] [Algebra ℚ_[ell] L] (n : ℕ) :=
  L ⊗[ℚ_[ell]] EulerRationalH N t ell n

end
end PaperIII.ArchiveEulerCohomology
