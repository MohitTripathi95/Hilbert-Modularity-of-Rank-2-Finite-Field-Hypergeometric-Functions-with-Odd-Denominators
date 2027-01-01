import PaperIII.LevelFiveProjOverlap
import PaperIII.LevelFiveProjInverse

/-! Identify the actual degree-zero product chart with the Laurent chart,
and compare both ring maps of the overlap with the inversion gluing. -/
namespace PaperIII.LevelFiveProjLaurent
open Polynomial AlgebraicGeometry CategoryTheory
open LevelFiveProjectiveBase LevelFiveProjStandardCharts
open LevelFiveProjDehomogenization LevelFiveProjInverse LevelFiveProjOverlap
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K]

local instance overlapAlgebra (i j : Fin 2) :
    Algebra (AwayChart K i) (ProductChart K i j) :=
  (firstOverlapMap K i j).toAlgebra

local instance overlapLocalization (i j : Fin 2) :
    IsLocalization.Away (coordinateRatio K i j) (ProductChart K i j) := by
  have hr : coordinateRatio K i j = HomogeneousLocalization.Away.isLocalizationElem
      (coordinate_homogeneous K i) (coordinate_homogeneous K j) := by
    rw [ratio_fraction]
    unfold HomogeneousLocalization.Away.isLocalizationElem
    simp only [pow_one]
  rw [hr]
  exact HomogeneousLocalization.Away.isLocalization_mul
    (coordinate_homogeneous K i) (coordinate_homogeneous K j) rfl (by decide)

theorem chart_symm_X (i j : Fin 2) (h : j ≠ i) :
    (chartRingEquiv K i j h).symm (X : K[X]) = coordinateRatio K i j := by
  apply (chartRingEquiv K i j h).injective
  rw [RingEquiv.apply_symm_apply]
  exact (dehom_ratio K i j h).symm

theorem chart_powers (i j : Fin 2) (h : j ≠ i) :
    (Submonoid.powers (X : K[X])).map (chartRingEquiv K i j h).symm.toMonoidHom =
      Submonoid.powers (coordinateRatio K i j) := by
  rw [Submonoid.map_powers]
  change Submonoid.powers ((chartRingEquiv K i j h).symm X) = _
  rw [chart_symm_X K i j h]

def overlapRingEquiv (i j : Fin 2) (h : j ≠ i) :
    Laurent K ≃+* ProductChart K i j :=
  IsLocalization.ringEquivOfRingEquiv (Laurent K) (ProductChart K i j)
    (chartRingEquiv K i j h).symm (chart_powers K i j h)

theorem overlap_equiv_polynomial (i j : Fin 2) (h : j ≠ i) (p : K[X]) :
    overlapRingEquiv K i j h (algebraMap K[X] (Laurent K) p) =
      firstOverlapMap K i j (chartPolynomialMap K i j p) := by
  unfold overlapRingEquiv
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  change firstOverlapMap K i j ((chartRingEquiv K i j h).symm p) = _
  rw [chartRingEquiv_symm_apply]

theorem overlap_equiv_coord (i j : Fin 2) (h : j ≠ i) :
    overlapRingEquiv K i j h (baseCoord K) =
      firstOverlapMap K i j (coordinateRatio K i j) := by
  rw [baseCoord, overlap_equiv_polynomial]
  change firstOverlapMap K i j (Polynomial.eval₂ _ _ X) = _
  rw [Polynomial.eval₂_X]

theorem overlap_equiv_inv (i j : Fin 2) (h : j ≠ i) :
    overlapRingEquiv K i j h (baseInv K) =
      secondOverlapMap K i j (coordinateRatio K j i) := by
  have e := congrArg (overlapRingEquiv K i j h) (base_coord_inv K)
  rw [map_mul, map_one, overlap_equiv_coord] at e
  have hr := overlap_ratios_inverse K i j
  calc
    _ = (secondOverlapMap K i j (coordinateRatio K j i) *
        firstOverlapMap K i j (coordinateRatio K i j)) *
        overlapRingEquiv K i j h (baseInv K) := by rw [mul_comm _ (firstOverlapMap K i j _), hr, one_mul]
    _ = _ := by rw [mul_assoc, e, mul_one]

theorem overlap_first_ring (i j : Fin 2) (h : j ≠ i) :
    (overlapRingEquiv K i j h).toRingHom.comp (algebraMap K[X] (Laurent K)) =
      (firstOverlapMap K i j).comp (chartPolynomialMap K i j) := by
  apply RingHom.ext
  exact overlap_equiv_polynomial K i j h

theorem overlap_second_ring (i j : Fin 2) (h : j ≠ i) :
    (overlapRingEquiv K i j h).toRingHom.comp
      ((baseFlip K).toRingHom.comp (algebraMap K[X] (Laurent K))) =
      (secondOverlapMap K i j).comp (chartPolynomialMap K j i) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    have hc : baseFlip K (algebraMap K[X] (Laurent K) (C a)) =
        algebraMap K[X] (Laurent K) (C a) := by
      change baseFlip K (algebraMap K (Laurent K) a) = algebraMap K (Laurent K) a
      exact (baseFlip K).commutes a
    change overlapRingEquiv K i j h (baseFlip K (algebraMap K[X] (Laurent K) (C a))) =
      secondOverlapMap K i j (chartPolynomialMap K j i (C a))
    rw [hc, overlap_equiv_polynomial]
    change firstOverlapMap K i j (Polynomial.eval₂ _ _ (C a)) =
      secondOverlapMap K i j (Polynomial.eval₂ _ _ (C a))
    simp only [Polynomial.eval₂_C, RingHom.comp_apply]
    unfold firstOverlapMap secondOverlapMap
    rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
      HomogeneousLocalization.awayMap_fromZeroRingHom]
  · change overlapRingEquiv K i j h (baseFlip K (baseCoord K)) =
      secondOverlapMap K i j (chartPolynomialMap K j i X)
    rw [baseFlip_coord, overlap_equiv_inv]
    change _ = secondOverlapMap K i j (Polynomial.eval₂ _ _ X)
    rw [Polynomial.eval₂_X]

end
end PaperIII.LevelFiveProjLaurent
