import PaperIII.GPRVInversionChart
import PaperIII.GPRVNormalizationExtension
import PaperIII.NormalizationIntegration

/-! Track F: the actual open-chart cover and inversion. The global
smooth proper model and cohomological realization remain separate. -/
namespace PaperIII.ParallelGeometry
open GPRVInversionChart
variable {F : Type*} [Field F]

def EulerOpenPoint (N m : ℕ) (t : F) :=
  {p : F × F // p.1 ≠ 0 ∧ 1-p.1 ≠ 0 ∧ 1-t*p.1 ≠ 0 ∧
    p.2 ≠ 0 ∧ p.2^N = (eulerRatio t p.1)^m}

def eulerOpenInvolution (N m : ℕ) (t : F) (ht : t ≠ 0) :
    EulerOpenPoint N m t → EulerOpenPoint N m t := by
  intro p
  refine ⟨((t*p.val.1)⁻¹,p.val.2⁻¹),?_⟩
  obtain ⟨hx,h1,h2,hy,hY⟩ := p.property
  let x := p.val.1
  let y := p.val.2
  have htx : t*x ≠ 0 := mul_ne_zero ht hx
  refine ⟨inv_ne_zero htx,?_,?_,inv_ne_zero hy,?_⟩
  · intro h
    have he : (t*x)⁻¹ = 1 := by linear_combination -h
    have hh := congrArg Inv.inv he
    simp at hh
    exact h2 (by linear_combination -hh)
  · intro h
    have he : t*(t*x)⁻¹ = 1 := by linear_combination -h
    have hh := (div_eq_iff htx).mp (by simpa [div_eq_mul_inv] using he : t/(t*x)=1)
    have hx1 : x = 1 := by
      apply mul_left_cancel₀ ht
      simpa using hh.symm
    exact h1 (by
      change 1 - x = 0
      rw [hx1,sub_self])
  · exact inversion_preserves_euler N m t x y ht hx h1 h2 hY

theorem euler_open_involution_square (N m : ℕ) (t : F) (ht : t ≠ 0)
    (p : EulerOpenPoint N m t) :
    eulerOpenInvolution N m t ht (eulerOpenInvolution N m t ht p) = p := by
  apply Subtype.ext
  change ((t*(t*p.val.1)⁻¹)⁻¹,(p.val.2⁻¹)⁻¹) = p.val
  exact inversion_twice t p.val.1 p.val.2 ht p.property.1

def eulerOpenEquiv (N m : ℕ) (t : F) (ht : t ≠ 0) :
    EulerOpenPoint N m t ≃ EulerOpenPoint N m t :=
  { toFun := eulerOpenInvolution N m t ht
    invFun := eulerOpenInvolution N m t ht
    left_inv := euler_open_involution_square N m t ht
    right_inv := euler_open_involution_square N m t ht }

theorem euler_open_jacobian (N m : ℕ) (t : F) (hN : (N:F) ≠ 0)
    (p : EulerOpenPoint N m t) :
    ((normalizedFiberPolynomial N m t p.val.1).derivative).eval p.val.2 ≠ 0 :=
  normalized_fiber_derivative_ne_zero N m t p.val.1 p.val.2 hN
    p.property.1 p.property.2.1 p.property.2.2.1 p.property.2.2.2.2

end PaperIII.ParallelGeometry
