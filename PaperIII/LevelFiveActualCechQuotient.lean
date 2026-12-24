import PaperIII.LevelFiveOverlapCoordinates
import PaperIII.LevelFiveLaurentGenus

/-! The cokernel of the two actual chart restriction maps on their
common Laurent overlap. This is the affine-cover Cech coefficient
calculation. The comparison with derived structure-sheaf H^1 is a
separate theorem, not replaced by an assumption that the genus is two. -/
namespace PaperIII.LevelFiveActualCechQuotient
open Polynomial LaurentPolynomial LevelFiveChartOverlap LevelFiveSexticGeometry
open LevelFiveChartCoordinates LevelFiveLocalizedBasis LevelFiveOverlapCoordinates
open LevelFiveLaurentGenus
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- Reuse the canonical self action verified in the two imported modules.
set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfModule (p : K[X]) :
    Module (ChartRing p) (ChartRing p) := Semiring.toModule

set_option backward.isDefEq.respectTransparency true in
local instance (priority := 3000) chartRingSelfDistribMulAction (p : K[X]) :
    DistribMulAction (ChartRing p) (ChartRing p) :=
  (chartRingSelfModule p).toDistribMulAction

theorem even_polynomial_sum (f : LaurentPolynomial K) :
    ∃ a b : K[X], a.toLaurent + invert b.toLaurent = f := by
  let u : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n : ℤ => 0 ≤ n))
  let v : LaurentPolynomial K := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun n : ℤ => n < 0))
  have hu : u ∈ positivePart K := by
    intro n hn
    change (f.coeff.filter (fun n : ℤ => 0 ≤ n)) n = 0
    simp [Finsupp.filter_apply, show ¬ 0 ≤ n by omega]
  have hv : invert v ∈ positivePart K := by
    intro n hn
    rw [show (invert v).coeff n = v.coeff (-n) from invert_apply v n]
    change (f.coeff.filter (fun n : ℤ => n < 0)) (-n) = 0
    rw [Finsupp.filter_apply, if_neg (show ¬ -n < 0 by omega)]
  obtain ⟨a,ha⟩ := (affine_polynomial_image K u).mp hu
  obtain ⟨b,hb⟩ := (affine_polynomial_image K (invert v)).mp hv
  refine ⟨a,b,?_⟩
  rw [ha,hb,involutive_invert]
  apply LaurentPolynomial.ext
  intro n
  change (f.coeff.filter (fun n : ℤ => 0 ≤ n)) n +
    (f.coeff.filter (fun n : ℤ => n < 0)) n = f.coeff n
  by_cases hn : 0 ≤ n
  · simp [Finsupp.filter_apply,hn,show ¬ n < 0 by omega]
  · simp [Finsupp.filter_apply,hn,show n < 0 by omega]

variable (t : K)

def affineRestriction : ChartRing (sextic t) →ₗ[K] Overlap (sextic t) :=
  (IsScalarTower.toAlgHom K (ChartRing (sextic t)) (Overlap (sextic t))).toLinearMap

def infinityRestriction : ChartRing (infinitySextic t) →ₗ[K] Overlap (sextic t) :=
  (overlapEquiv t).symm.toLinearEquiv.toLinearMap.comp
    (IsScalarTower.toAlgHom K (ChartRing (infinitySextic t)) (Overlap (infinitySextic t))).toLinearMap

theorem affine_restriction_coordinates (z : ChartRing (sextic t)) :
    overlapCoordinates (sextic t) (affineRestriction t z) =
      fun i => (chartCoordinates (sextic t) z i).toLaurent := by
  funext i
  exact overlap_coordinates_localization (sextic t) z i

theorem infinity_restriction_coordinates (z : ChartRing (infinitySextic t)) :
    overlapCoordinates (sextic t) (infinityRestriction t z) =
      ![invert (chartCoordinates (infinitySextic t) z 0).toLaurent,
        invert (chartCoordinates (infinitySextic t) z 1).toLaurent * T (-3)] := by
  change overlapCoordinates (sextic t) ((overlapEquiv t).symm
    (algebraMap (ChartRing (infinitySextic t)) (Overlap (infinitySextic t)) z)) = _
  rw [infinity_to_affine_coordinates, overlap_coordinates_localization,
    overlap_coordinates_localization]

def actualClassMap : Overlap (sextic t) →ₗ[K] (K × K) :=
  (twoCoefficients K).comp
    ((LinearMap.proj 1 : (Fin 2 → LaurentPolynomial K) →ₗ[K] LaurentPolynomial K).comp
      (overlapCoordinatesK (sextic t)).toLinearMap)

theorem actualClassMap_apply (z : Overlap (sextic t)) :
    actualClassMap t z = twoCoefficients K (overlapCoordinates (sextic t) z 1) := rfl

theorem actualClassMap_surjective : Function.Surjective (actualClassMap t) := by
  intro c
  obtain ⟨f,hf⟩ := twoCoefficients_surjective K c
  refine ⟨(overlapCoordinates (sextic t)).symm ![0,f],?_⟩
  rw [actualClassMap_apply, LinearEquiv.apply_symm_apply]
  exact hf

theorem actualClassMap_kernel :
    LinearMap.ker (actualClassMap t) =
      LinearMap.range (affineRestriction t) ⊔ LinearMap.range (infinityRestriction t) := by
  ext x
  constructor
  · intro hx
    have hx' : overlapCoordinates (sextic t) x 1 ∈ positivePart K ⊔ negativeTail K := by
      rw [← kernel_is_two_chart_sum]
      apply LinearMap.mem_ker.mpr
      exact (LinearMap.mem_ker.mp hx : actualClassMap t x = 0)
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨b,hb⟩ := (affine_polynomial_image K u).mp hu
    obtain ⟨d,hd⟩ := (infinity_polynomial_image K v).mp hv
    obtain ⟨a,c,hac⟩ := even_polynomial_sum (overlapCoordinates (sextic t) x 0)
    let A := (chartCoordinates (sextic t)).symm ![a,b]
    let B := (chartCoordinates (infinitySextic t)).symm ![c,d]
    refine Submodule.mem_sup.mpr
      ⟨affineRestriction t A,⟨A,rfl⟩,infinityRestriction t B,⟨B,rfl⟩,?_⟩
    apply (overlapCoordinates (sextic t)).injective
    rw [map_add, affine_restriction_coordinates, infinity_restriction_coordinates]
    dsimp only [A,B]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i
    · exact hac
    · exact (congrArg₂ (· + ·) hb hd).trans huv
  · intro hx
    obtain ⟨a,⟨A,rfl⟩,b,⟨B,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    apply LinearMap.mem_ker.mpr
    rw [actualClassMap_apply,map_add,affine_restriction_coordinates,infinity_restriction_coordinates]
    change twoCoefficients K ((chartCoordinates (sextic t) A 1).toLaurent +
      invert (chartCoordinates (infinitySextic t) B 1).toLaurent * T (-3)) = 0
    apply LinearMap.mem_ker.mp
    rw [kernel_is_two_chart_sum]
    exact Submodule.mem_sup.mpr ⟨_,
      (affine_polynomial_image K _).mpr ⟨_,rfl⟩, _,
      (infinity_polynomial_image K _).mpr ⟨_,rfl⟩,rfl⟩

def actualCechQuotientEquiv :
    (Overlap (sextic t) ⧸
      (LinearMap.range (affineRestriction t) ⊔ LinearMap.range (infinityRestriction t))) ≃ₗ[K] (K × K) := by
  rw [← actualClassMap_kernel t]
  exact (actualClassMap t).quotKerEquivOfSurjective (actualClassMap_surjective t)

theorem actualCechQuotient_finrank :
    Module.finrank K (Overlap (sextic t) ⧸
      (LinearMap.range (affineRestriction t) ⊔ LinearMap.range (infinityRestriction t))) = 2 := by
  rw [(actualCechQuotientEquiv t).finrank_eq]
  simp

end
end PaperIII.LevelFiveActualCechQuotient
