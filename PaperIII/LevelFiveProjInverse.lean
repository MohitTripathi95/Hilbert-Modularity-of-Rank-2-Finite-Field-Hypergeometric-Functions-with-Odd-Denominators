import PaperIII.LevelFiveProjDehomogenization
import Mathlib.RingTheory.Localization.FractionRing

/-! Actual opposite inverse on the degree-zero Proj chart.
Use homogeneity in the fraction field of the binary polynomial ring.
Proof candidates: require the independent strict audits before integration. -/
namespace PaperIII.LevelFiveProjInverse
open Polynomial AlgebraicGeometry
open LevelFiveProjStandardCharts LevelFiveProjDehomogenization
noncomputable section
universe u
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

theorem homogeneous_dehom_zero (i j : Fin 2) (h : j ≠ i)
    (n : ℕ) (a : BinaryRing K) (ha : a.IsHomogeneous n)
    (hz : binaryDehom K i a = 0) : a = 0 := by
  classical
  let B := BinaryRing K
  let S := FractionRing B
  let f : B →+* S := algebraMap B S
  let g : K →+* S := f.comp MvPolynomial.C
  let c : S := f (MvPolynomial.X i)
  have hf : Function.Injective f := IsFractionRing.injective B S
  have hc : c ≠ 0 := by
    intro hc0
    exact MvPolynomial.X_ne_zero i (hf (hc0.trans (map_zero f).symm))
  let v : Fin 2 → S := fun k => if k = i then 1 else f (MvPolynomial.X k) / c
  let e : K[X] →+* S := Polynomial.eval₂RingHom g (f (MvPolynomial.X j) / c)
  have hev : e (binaryDehom K i a) = MvPolynomial.eval₂ g v a := by
    change e (MvPolynomial.eval₂ Polynomial.C (fun k => if k = i then 1 else X) a) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hcoeff : e.comp (Polynomial.C : K →+* K[X]) = g := by
      apply RingHom.ext
      intro x
      change Polynomial.eval₂ g (f (MvPolynomial.X j) / c) (C x) = g x
      exact Polynomial.eval₂_C _ _ _
    rw [hcoeff]
    congr 1
    funext k
    by_cases hk : k = i
    · simp [v, hk]
    · have hkj : k = j := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      subst k
      simp only [Function.comp_apply, if_neg h, v]
      change Polynomial.eval₂ g (f (MvPolynomial.X j) / c) X = _
      exact Polynomial.eval₂_X _ _
  have hv : c • v = f ∘ (MvPolynomial.X : Fin 2 → B) := by
    funext k
    change c * v k = f (MvPolynomial.X k)
    by_cases hk : k = i
    · subst k
      simp [v, c]
    · simp only [v, if_neg hk]
      field_simp
  have hs := (ha.map g).eval₂_smul (RingHom.id S) c v
  simp only [MvPolynomial.eval₂_map, RingHom.id_comp, RingHom.id_apply] at hs
  rw [hv] at hs
  have he : MvPolynomial.eval₂ g (f ∘ (MvPolynomial.X : Fin 2 → B)) a = f a := by
    change MvPolynomial.eval₂ (f.comp MvPolynomial.C) (f ∘ MvPolynomial.X) a = f a
    rw [← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta]
  rw [he, ← hev, hz, map_zero, mul_zero] at hs
  exact hf (hs.trans (map_zero f).symm)

theorem dehom_zero (i j : Fin 2) (h : j ≠ i) (x : AwayChart K i)
    (hx : dehomMap K i x = 0) : x = 0 := by
  obtain ⟨n,a,ha,rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (grade K) (coordinate_homogeneous K i) x
  rw [dehom_fraction] at hx
  have hh : a.IsHomogeneous n := by simpa using ha
  have hzero := homogeneous_dehom_zero K i j h n a hh hx
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero]
  simp [hzero, Localization.mk_zero]

theorem dehom_injective (i j : Fin 2) (h : j ≠ i) :
    Function.Injective (dehomMap K i) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply dehom_zero K i j h
  rw [map_sub, hab, sub_self]

theorem dehom_polynomial_rightInverse (i j : Fin 2) (h : j ≠ i) :
    Function.RightInverse (dehomMap K i) (chartPolynomialMap K i j) := by
  intro x
  apply dehom_injective K i j h
  exact dehom_polynomial_leftInverse K i j h (dehomMap K i x)

def chartRingEquiv (i j : Fin 2) (h : j ≠ i) : AwayChart K i ≃+* K[X] :=
  RingEquiv.ofBijective (dehomMap K i)
    ⟨dehom_injective K i j h, dehom_surjective K i j h⟩

theorem chartRingEquiv_symm_apply (i j : Fin 2) (h : j ≠ i) (p : K[X]) :
    (chartRingEquiv K i j h).symm p = chartPolynomialMap K i j p := by
  apply (chartRingEquiv K i j h).injective
  rw [RingEquiv.apply_symm_apply]
  exact (dehom_polynomial_leftInverse K i j h p).symm

end
end PaperIII.LevelFiveProjInverse
