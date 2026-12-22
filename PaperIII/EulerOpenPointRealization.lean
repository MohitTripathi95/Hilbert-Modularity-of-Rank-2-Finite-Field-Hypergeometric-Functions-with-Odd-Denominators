import PaperIII.EulerOpenFrobenius
import PaperIII.EulerTwistedFibreCount

/-! Identify field-valued points of the actual branch-free Euler
coordinate ring with the finite-fibre equation and the branch-unit
condition. This links the fibre counts to the actual affine scheme.
It is not yet the compact-support Lefschetz trace comparison. -/
namespace PaperIII.EulerOpenPointRealization
open Polynomial ActualEulerGeneralDeck Manuscript16Parameters
noncomputable section
variable {K : Type*} [Field K] (N m : ℕ) (t : K)
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def PointData := {xy : K × K //
  xy.2^N = (radicand N m t).eval xy.1 ∧
    (ArchiveEulerScheme.branchProduct t).eval xy.1 ≠ 0}

def rootPoint (x : PointData N m t) : RootRing N m t →ₐ[K] K :=
  AdjoinRoot.liftAlgHom (eulerPolynomial N m t) (aeval x.1.1) x.1.2 (by
    change Polynomial.eval₂ (aeval x.1.1).toRingHom x.1.2
      (X^N-C (radicand N m t)) = 0
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C]
    change x.1.2^N - (radicand N m t).eval x.1.1 = 0
    exact sub_eq_zero.mpr x.2.1)

theorem root_point_of (x : PointData N m t) (p : K[X]) :
    rootPoint N m t x (AdjoinRoot.of (eulerPolynomial N m t) p) = p.eval x.1.1 :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem root_point_root (x : PointData N m t) :
    rootPoint N m t x (AdjoinRoot.root (eulerPolynomial N m t)) = x.1.2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

def openPoint (x : PointData N m t) : openRootRing N m t →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom (denominator N m t)
    (f := rootPoint N m t x) (by
      change IsUnit (rootPoint N m t x
        (AdjoinRoot.of (eulerPolynomial N m t) (ArchiveEulerScheme.branchProduct t)))
      rw [root_point_of]
      exact isUnit_iff_ne_zero.mpr x.2.2)

theorem open_point_base (x : PointData N m t) (a : RootRing N m t) :
    openPoint N m t x (algebraMap (RootRing N m t) (openRootRing N m t) a) =
      rootPoint N m t x a := by
  unfold openPoint
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

def xCoordinate : openRootRing N m t :=
  algebraMap (RootRing N m t) (openRootRing N m t)
    (AdjoinRoot.of (eulerPolynomial N m t) X)

def yCoordinate : openRootRing N m t :=
  algebraMap (RootRing N m t) (openRootRing N m t)
    (AdjoinRoot.root (eulerPolynomial N m t))

theorem open_point_x (x : PointData N m t) :
    openPoint N m t x (xCoordinate N m t) = x.1.1 := by
  rw [xCoordinate,open_point_base,root_point_of,eval_X]

theorem open_point_y (x : PointData N m t) :
    openPoint N m t x (yCoordinate N m t) = x.1.2 := by
  rw [yCoordinate,open_point_base,root_point_root]

theorem openPoint_injective : Function.Injective (openPoint N m t) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact (open_point_x N m t a).symm.trans
      ((congrArg (fun f : openRootRing N m t →ₐ[K] K => f (xCoordinate N m t)) h).trans
        (open_point_x N m t b))
  · exact (open_point_y N m t a).symm.trans
      ((congrArg (fun f : openRootRing N m t →ₐ[K] K => f (yCoordinate N m t)) h).trans
        (open_point_y N m t b))

theorem point_polynomial (φ : openRootRing N m t →ₐ[K] K) (p : K[X]) :
    φ (algebraMap (RootRing N m t) (openRootRing N m t)
      (AdjoinRoot.of (eulerPolynomial N m t) p)) = p.eval (φ (xCoordinate N m t)) := by
  have h : φ.comp (IsScalarTower.toAlgHom K K[X] (openRootRing N m t)) =
      aeval (φ (xCoordinate N m t)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,aeval_X]
    rfl
  exact AlgHom.congr_fun h p

def pointDataOf (φ : openRootRing N m t →ₐ[K] K) : PointData N m t :=
  ⟨(φ (xCoordinate N m t),φ (yCoordinate N m t)), by
    constructor
    · have he := congrArg (φ.toRingHom.comp
          (algebraMap (RootRing N m t) (openRootRing N m t))) (root_equation N m t)
      change φ (algebraMap (RootRing N m t) (openRootRing N m t)
          ((AdjoinRoot.root (eulerPolynomial N m t))^N)) =
        φ (algebraMap (RootRing N m t) (openRootRing N m t)
          (AdjoinRoot.of (eulerPolynomial N m t) (radicand N m t))) at he
      rw [map_pow, map_pow,point_polynomial] at he
      exact he
    · have hu := IsUnit.map φ.toRingHom
        (IsLocalization.Away.algebraMap_isUnit (S := openRootRing N m t) (denominator N m t))
      change IsUnit (φ (algebraMap (RootRing N m t) (openRootRing N m t)
        (AdjoinRoot.of (eulerPolynomial N m t) (ArchiveEulerScheme.branchProduct t)))) at hu
      rw [point_polynomial] at hu
      exact isUnit_iff_ne_zero.mp hu⟩

theorem open_point_surjective : Function.Surjective (openPoint N m t) := by
  intro φ
  refine ⟨pointDataOf N m t φ,?_⟩
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m t))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change openPoint N m t (pointDataOf N m t φ)
      (algebraMap (RootRing N m t) (openRootRing N m t)
        (AdjoinRoot.of (eulerPolynomial N m t) a)) = _
    rw [open_point_base,root_point_of]
    exact (point_polynomial N m t φ a).symm
  · change openPoint N m t (pointDataOf N m t φ) (yCoordinate N m t) = _
    rw [open_point_y]
    rfl

def pointEquiv : PointData N m t ≃ (openRootRing N m t →ₐ[K] K) :=
  Equiv.ofBijective (openPoint N m t) ⟨openPoint_injective N m t,open_point_surjective N m t⟩

end
end PaperIII.EulerOpenPointRealization
