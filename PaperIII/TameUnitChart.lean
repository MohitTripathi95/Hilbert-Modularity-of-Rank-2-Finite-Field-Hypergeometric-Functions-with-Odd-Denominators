import PaperIII.TameBranchParameter
import PaperIII.EulerRelativeEtale

/-! Actual split local charts including the extraction of the local
unit. Starting from y^N = x^m u(x), adjoin an Nth root of
u(s^N) over the localized polynomial ring in s. The resulting
standard etale algebra has the map x ↦ s^N, y ↦ s^m z.
This constructs a tame local chart after unit extraction; the
descent/normalization and proper global gluing are separate. -/
namespace PaperIII.TameUnitChart
open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {R : Type*} [CommRing R]

def pulledUnit (N : ℕ) (u : R[X]) : R[X] :=
  TameBranchParameter.baseMap N u

abbrev ChartBase (N : ℕ) (u : R[X]) :=
  Localization.Away (pulledUnit N u)

def unitValue (N : ℕ) (u : R[X]) : (ChartBase N u)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := ChartBase N u) (pulledUnit N u)).unit

theorem unitValue_coe (N : ℕ) (u : R[X]) :
    (unitValue N u : ChartBase N u) =
      algebraMap R[X] (ChartBase N u) (pulledUnit N u) :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := ChartBase N u) (pulledUnit N u)).unit_spec

def unitPair (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) : StandardEtalePair (ChartBase N u) :=
  EulerRelativeEtale.kummerPair N hN hn.unit (unitValue N u) hn.unit_spec

abbrev Chart (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) := (unitPair N u hN hn).Ring

theorem unit_chart_etale (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    Algebra.Etale (ChartBase N u) (Chart N u hN hn) := inferInstance

def parameter (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) : Chart N u hN hn :=
  algebraMap (ChartBase N u) (Chart N u hN hn)
    (algebraMap R[X] (ChartBase N u) X)

def baseHom (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) : R[X] →+* Chart N u hN hn :=
  (algebraMap (ChartBase N u) (Chart N u hN hn)).comp
    ((algebraMap R[X] (ChartBase N u)).comp
      (TameBranchParameter.baseMap N))

theorem baseHom_X (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    baseHom N u hN hn X = (parameter N u hN hn)^N := by
  simp [baseHom,parameter,TameBranchParameter.baseMap_X]

theorem unit_root_equation (N : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    (unitPair N u hN hn).X^N = baseHom N u hN hn u := by
  have h := (unitPair N u hN hn).hasMap_X.1
  change aeval (unitPair N u hN hn).X
    (X^N - C (unitValue N u : ChartBase N u)) = 0 at h
  simp only [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at h
  rw [unitValue_coe] at h
  exact h

def localEquation (N m : ℕ) (u : R[X]) : (R[X])[X] :=
  X^N - C (X^m*u)

theorem localRelation (N m : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    (localEquation N m u).eval₂ (baseHom N u hN hn)
      ((parameter N u hN hn)^m * (unitPair N u hN hn).X) = 0 := by
  rw [localEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_mul,map_pow,
    baseHom_X,mul_pow,unit_root_equation]
  rw [← pow_mul,← pow_mul,Nat.mul_comm m N,sub_self]

def localMap (N m : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    AdjoinRoot (localEquation N m u) →+* Chart N u hN hn :=
  AdjoinRoot.lift (baseHom N u hN hn)
    ((parameter N u hN hn)^m * (unitPair N u hN hn).X)
    (localRelation N m u hN hn)

theorem localMap_root (N m : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    localMap N m u hN hn (AdjoinRoot.root (localEquation N m u)) =
      (parameter N u hN hn)^m * (unitPair N u hN hn).X :=
  AdjoinRoot.lift_root (localRelation N m u hN hn)

def localSchemeMap (N m : ℕ) (u : R[X]) (hN : N ≠ 0)
    (hn : IsUnit (N : ChartBase N u)) :
    Spec (CommRingCat.of (Chart N u hN hn)) ⟶
      Spec (CommRingCat.of (AdjoinRoot (localEquation N m u))) :=
  Spec.map (CommRingCat.ofHom (localMap N m u hN hn))

end
end PaperIII.TameUnitChart
