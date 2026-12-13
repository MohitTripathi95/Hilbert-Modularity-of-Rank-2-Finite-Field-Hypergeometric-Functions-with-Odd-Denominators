import PaperIII.LevelFiveSexticGeometry
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual coordinate rings of the two hyperelliptic charts and their
localizations at the horizontal coordinate. Construct the transition
and its inverse on those rings, not just on field-valued points. -/
namespace PaperIII.LevelFiveChartOverlap
open Polynomial LevelFiveSexticGeometry
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharZero K]

def infinitySextic (t : K) : K[X] :=
  (1-C 2*X)*(1-C 5*X^2+C 5*X^4+C (2-4*t)*X^5)

def eqn (p : K[X]) : (K[X])[X] := X^2-C p
abbrev ChartRing (p : K[X]) := AdjoinRoot (eqn p)
def horizontal (p : K[X]) : ChartRing p := AdjoinRoot.of (eqn p) X
abbrev Overlap (p : K[X]) := Localization.Away (horizontal p)
def coord (p : K[X]) : Overlap p := algebraMap (ChartRing p) (Overlap p) (horizontal p)
def invCoord (p : K[X]) : Overlap p := IsLocalization.Away.invSelf (horizontal p)
def ordinate (p : K[X]) : Overlap p :=
  algebraMap (ChartRing p) (Overlap p) (AdjoinRoot.root (eqn p))

theorem coord_inv (p : K[X]) : coord p * invCoord p = 1 :=
  IsLocalization.Away.mul_invSelf (horizontal p)

theorem polynomial_map (p r : K[X]) :
    algebraMap (ChartRing p) (Overlap p) (AdjoinRoot.of (eqn p) r) =
      aeval (coord p) r := by
  let f : K[X] →ₐ[K] Overlap p :=
    IsScalarTower.toAlgHom K (K[X]) (Overlap p)
  have hf : f = aeval (coord p) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun hf r

theorem ordinate_square (p : K[X]) : ordinate p^2 = aeval (coord p) p := by
  have h := AdjoinRoot.eval₂_root (eqn p)
  change Polynomial.eval₂ (AdjoinRoot.of (eqn p)) (AdjoinRoot.root (eqn p))
    (X^2-C p) = 0 at h
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C] at h
  rw [ordinate,← map_pow,sub_eq_zero.mp h,polynomial_map]

/-- Reversal identity over arbitrary rings, where the two coordinates
are actual inverses. No fraction-field cancellation is required. -/
theorem reversal_identity {S : Type*} [CommRing S] (t a b : S)
    (hab : a*b = 1) :
    b^6*((a-2)*(a^5-5*a^3+5*a+2-4*t)) =
      (1-2*b)*(1-5*b^2+5*b^4+(2-4*t)*b^5) := by
  have h1 : b*(a-2) = 1-2*b := by linear_combination hab
  have h2 : b^5*(a^5-5*a^3+5*a+2-4*t) =
      1-5*b^2+5*b^4+(2-4*t)*b^5 := by
    calc
      _ = (a*b)^5-5*(a*b)^3*b^2+5*(a*b)*b^4+(2-4*t)*b^5 := by ring
      _ = _ := by rw [hab]; ring
  calc
    _ = (b*(a-2))*(b^5*(a^5-5*a^3+5*a+2-4*t)) := by ring
    _ = _ := by rw [h1,h2]

theorem reverse_at_infinity (t : K) :
    aeval (invCoord (infinitySextic t)) (sextic t) =
      invCoord (infinitySextic t)^6 *
        aeval (coord (infinitySextic t)) (infinitySextic t) := by
  let p := infinitySextic t
  have h := reversal_identity (algebraMap K (Overlap p) t) (invCoord p) (coord p)
    ((mul_comm _ _).trans (coord_inv p))
  have hp : invCoord p^6 * coord p^6 = 1 := by
    rw [← mul_pow,mul_comm,coord_inv,one_pow]
  have he := congrArg (fun z : Overlap p => invCoord p^6*z) h
  rw [← mul_assoc,hp,one_mul] at he
  simpa only [p,sextic,dicksonFive,infinitySextic,map_mul,map_sub,map_add,map_pow,
    map_one,map_ofNat,aeval_mul,aeval_add,aeval_sub,aeval_X_pow,aeval_one,aeval_X,aeval_C] using he

theorem reverse_at_affine (t : K) :
    aeval (invCoord (sextic t)) (infinitySextic t) =
      invCoord (sextic t)^6 * aeval (coord (sextic t)) (sextic t) := by
  simpa only [sextic,dicksonFive,infinitySextic,map_mul,map_sub,map_add,map_pow,
    map_one,map_ofNat,aeval_mul,aeval_add,aeval_sub,aeval_X_pow,aeval_one,aeval_X,aeval_C] using
    (reversal_identity (algebraMap K (Overlap (sextic t)) t)
      (coord (sextic t)) (invCoord (sextic t)) (coord_inv (sextic t))).symm

variable (p q : K[X])
variable (h : aeval (invCoord q) p = invCoord q^6 * aeval (coord q) q)
include h

theorem flip_root_relation :
    (eqn p).eval₂ (aeval (invCoord q) : K[X] →ₐ[K] Overlap q)
      (invCoord q^3*ordinate q) = 0 := by
  change Polynomial.eval₂ (aeval (invCoord q)).toRingHom _ (X^2-C p) = 0
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
    mul_pow,← pow_mul,ordinate_square]
  change invCoord q ^ (3*2) * aeval (coord q) q - aeval (invCoord q) p = 0
  rw [h]
  norm_num

def flipChart : ChartRing p →ₐ[K] Overlap q :=
  AdjoinRoot.liftAlgHom (eqn p) (aeval (invCoord q)) (invCoord q^3*ordinate q)
    (flip_root_relation p q h)

theorem flipChart_horizontal : flipChart p q h (horizontal p) = invCoord q := by
  rw [horizontal,flipChart,AdjoinRoot.liftAlgHom_of,aeval_X]

theorem flipChart_unit : IsUnit (flipChart p q h (horizontal p)) := by
  rw [flipChart_horizontal]
  exact isUnit_iff_exists_inv.mpr ⟨coord q,(mul_comm _ _).trans (coord_inv q)⟩

def flip : Overlap p →ₐ[K] Overlap q :=
  IsLocalization.Away.liftAlgHom (horizontal p) (flipChart_unit p q h)

theorem flip_coord : flip p q h (coord p) = invCoord q := by
  change IsLocalization.Away.lift (horizontal p) (flipChart_unit p q h)
    (algebraMap (ChartRing p) (Overlap p) (horizontal p)) = _
  rw [IsLocalization.Away.lift_eq,flipChart_horizontal]

theorem flip_ordinate : flip p q h (ordinate p) = invCoord q^3*ordinate q := by
  change IsLocalization.Away.lift (horizontal p) (flipChart_unit p q h)
    (algebraMap (ChartRing p) (Overlap p) (AdjoinRoot.root (eqn p))) = _
  rw [IsLocalization.Away.lift_eq,flipChart,AdjoinRoot.liftAlgHom_root]

theorem flip_inverse_coord : flip p q h (invCoord p) = coord q := by
  have he := congrArg (flip p q h) (coord_inv p)
  rw [map_mul,map_one,flip_coord] at he
  calc
    _ = (coord q * invCoord q) * flip p q h (invCoord p) := by rw [coord_inv,one_mul]
    _ = coord q := by rw [mul_assoc,he,mul_one]

/-- A homomorphism of a localized chart is determined by the two chart
coordinates. -/
omit h in
theorem overlap_ext {T : Type*} [CommRing T] [Algebra K T]
    (f g : Overlap p →ₐ[K] T) (hx : f (coord p) = g (coord p))
    (hy : f (ordinate p) = g (ordinate p)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (horizontal p))
  apply AdjoinRoot.ringHom_ext
  · have he : f.comp (aeval (coord p)) = g.comp (aeval (coord p)) := by
      apply Polynomial.algHom_ext
      simpa only [AlgHom.comp_apply,aeval_X] using hx
    apply RingHom.ext
    intro r
    change f (algebraMap (ChartRing p) (Overlap p) (AdjoinRoot.of (eqn p) r)) =
      g (algebraMap (ChartRing p) (Overlap p) (AdjoinRoot.of (eqn p) r))
    rw [polynomial_map]
    exact AlgHom.congr_fun he r
  · exact hy

theorem flip_comp_flip
    (h' : aeval (invCoord p) q = invCoord p^6 * aeval (coord p) p) :
    (flip q p h').comp (flip p q h) = AlgHom.id K (Overlap p) := by
  apply overlap_ext
  · simp only [AlgHom.comp_apply,AlgHom.id_apply,flip_coord,flip_inverse_coord]
  · simp only [AlgHom.comp_apply,AlgHom.id_apply,flip_ordinate,map_mul,map_pow,
      flip_inverse_coord]
    rw [← mul_assoc,← mul_pow,coord_inv,one_pow,one_mul]

def overlapEquiv (t : K) : Overlap (sextic t) ≃ₐ[K] Overlap (infinitySextic t) :=
  AlgEquiv.ofAlgHom (flip _ _ (reverse_at_infinity t)) (flip _ _ (reverse_at_affine t))
    (flip_comp_flip _ _ (reverse_at_affine t) (reverse_at_infinity t))
    (flip_comp_flip _ _ (reverse_at_infinity t) (reverse_at_affine t))

end
end PaperIII.LevelFiveChartOverlap
