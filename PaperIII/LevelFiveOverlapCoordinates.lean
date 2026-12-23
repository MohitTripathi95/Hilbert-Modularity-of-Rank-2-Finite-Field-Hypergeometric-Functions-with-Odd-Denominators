import PaperIII.LevelFiveLocalizedBasis

/-! The genuine gluing map in Laurent coefficient coordinates. On the
even coefficient it is inversion of the Laurent variable; on the odd
coefficient it is inversion followed by the weight-three transition. -/
namespace PaperIII.LevelFiveOverlapCoordinates
open Polynomial LaurentPolynomial LevelFiveChartOverlap LevelFiveLocalizedBasis
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable (p q : K[X])
variable (h : aeval (invCoord q) p = invCoord q^6 * aeval (coord q) q)
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- The chart self-action instances in LevelFiveLocalizedBasis are local to
-- that module. Reintroduce the same canonical actions here for gluing.
set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfModule (p : K[X]) :
    Module (ChartRing p) (ChartRing p) := Semiring.toModule

set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfDistribMulAction (p : K[X]) :
    DistribMulAction (ChartRing p) (ChartRing p) :=
  (chartRingSelfModule p).toDistribMulAction

theorem flip_laurent (a : LaurentPolynomial K) :
    flip p q h (algebraMap (LaurentPolynomial K) (Overlap p) a) =
      algebraMap (LaurentPolynomial K) (Overlap q) (invert a) := by
  have hm : (flip p q h).toRingHom.comp
      (algebraMap (LaurentPolynomial K) (Overlap p)) =
      (algebraMap (LaurentPolynomial K) (Overlap q)).comp
        (invert (R := K)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change flip p q h (algebraMap (LaurentPolynomial K) (Overlap p)
          ((C c : K[X]).toLaurent)) =
        algebraMap (LaurentPolynomial K) (Overlap q) (invert ((C c : K[X]).toLaurent))
      rw [Polynomial.toLaurent_C, invert_C, LaurentPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (LaurentPolynomial K) (Overlap p),
        ← IsScalarTower.algebraMap_apply K (LaurentPolynomial K) (Overlap q)]
      exact (flip p q h).commutes c
    · change flip p q h (algebraMap (LaurentPolynomial K) (Overlap p)
          (X : K[X]).toLaurent) =
        algebraMap (LaurentPolynomial K) (Overlap q) (invert (X : K[X]).toLaurent)
      rw [Polynomial.toLaurent_X, invert_T, laurent_coord, laurent_inv_coord, flip_coord]
  exact RingHom.congr_fun hm a

theorem flip_coordinate_values (z : Overlap p) :
    overlapCoordinates q (flip p q h z) =
      ![invert (overlapCoordinates p z 0),
        invert (overlapCoordinates p z 1) * T (-3)] := by
  apply (overlapCoordinates q).symm.injective
  rw [LinearEquiv.symm_apply_apply, overlap_coordinates_inverse]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [← overlap_coordinates_reconstruct p z]
  rw [map_add, map_mul, flip_laurent, flip_laurent, flip_ordinate, map_mul,
    laurent_inv_cube]
  ring

theorem infinity_to_affine_coordinates (t : K)
    (z : Overlap (infinitySextic t)) :
    overlapCoordinates (LevelFiveSexticGeometry.sextic t) ((overlapEquiv t).symm z) =
      ![invert (overlapCoordinates (infinitySextic t) z 0),
        invert (overlapCoordinates (infinitySextic t) z 1) * T (-3)] :=
  flip_coordinate_values _ _ (reverse_at_affine t) z

end
end PaperIII.LevelFiveOverlapCoordinates
