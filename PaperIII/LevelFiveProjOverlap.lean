import PaperIII.LevelFiveProjDehomogenization

/-! Actual transition on the homogeneous degree-zero overlap D_+(Xi Xj).
This is the overlap algebra, not yet a global comparison of glued schemes. -/
namespace PaperIII.LevelFiveProjOverlap
open Polynomial AlgebraicGeometry
open LevelFiveProjStandardCharts LevelFiveProjDehomogenization
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev ProductChart (i j : Fin 2) :=
  HomogeneousLocalization.Away (grade K) (MvPolynomial.X i * MvPolynomial.X j)

def firstOverlapMap (i j : Fin 2) : AwayChart K i →+* ProductChart K i j :=
  HomogeneousLocalization.awayMap (grade K) (coordinate_homogeneous K j) rfl

def secondOverlapMap (i j : Fin 2) : AwayChart K j →+* ProductChart K i j :=
  HomogeneousLocalization.awayMap (grade K) (coordinate_homogeneous K i)
    (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))

theorem ratio_fraction (i j : Fin 2) :
    coordinateRatio K i j = HomogeneousLocalization.Away.mk (grade K)
      (coordinate_homogeneous K i) 1 (MvPolynomial.X j)
      (by simpa using coordinate_homogeneous K j) := by
  unfold coordinateRatio HomogeneousLocalization.Away.mk
  congr 1
  <;> simp

theorem first_ratio_value (i j : Fin 2) :
    (firstOverlapMap K i j (coordinateRatio K i j)).val =
      Localization.mk ((MvPolynomial.X j : BinaryRing K) ^ 2)
        ⟨MvPolynomial.X i * MvPolynomial.X j, Submonoid.mem_powers _⟩ := by
  rw [ratio_fraction]
  unfold firstOverlapMap
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
  simp [pow_two]

theorem second_ratio_value (i j : Fin 2) :
    (secondOverlapMap K i j (coordinateRatio K j i)).val =
      Localization.mk ((MvPolynomial.X i : BinaryRing K) ^ 2)
        ⟨MvPolynomial.X i * MvPolynomial.X j, Submonoid.mem_powers _⟩ := by
  rw [ratio_fraction]
  unfold secondOverlapMap
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
  simp [pow_two]

theorem overlap_ratios_inverse (i j : Fin 2) :
    firstOverlapMap K i j (coordinateRatio K i j) *
      secondOverlapMap K i j (coordinateRatio K j i) = 1 := by
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  rw [HomogeneousLocalization.val_mul, first_ratio_value, second_ratio_value,
    HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

theorem first_overlap_ratio_unit (i j : Fin 2) :
    IsUnit (firstOverlapMap K i j (coordinateRatio K i j)) :=
  isUnit_iff_exists_inv.mpr ⟨_, overlap_ratios_inverse K i j⟩

theorem second_overlap_ratio_unit (i j : Fin 2) :
    IsUnit (secondOverlapMap K i j (coordinateRatio K j i)) :=
  isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans (overlap_ratios_inverse K i j)⟩

end
end PaperIII.LevelFiveProjOverlap
