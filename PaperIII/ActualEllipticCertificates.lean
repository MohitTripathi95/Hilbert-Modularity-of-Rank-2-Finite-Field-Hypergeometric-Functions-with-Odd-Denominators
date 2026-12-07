import PaperIII.ParallelPointCounts
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Track B: actual Mathlib Weierstrass curves, nonsingular points,
group law and exact count of the actual rational point type. -/
namespace PaperIII.ActualEllipticCertificates
open WeierstrassCurve
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def levelThree (t : ℚ) : WeierstrassCurve ℚ :=
  {a₁ := 1,a₂ := 0,a₃ := t/27,a₄ := 0,a₆ := 0}

theorem levelThree_discriminant (t : ℚ) :
    (levelThree t).Δ = t^3*(1-t)/3^9 := by
  simp only [levelThree,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem levelThree_elliptic (t : ℚ) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (levelThree t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero,levelThree_discriminant]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (sub_ne_zero.mpr (Ne.symm ht1))) (by norm_num)

theorem levelThree_origin_nonsingular (t : ℚ) (ht : t ≠ 0) :
    (levelThree t).toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero]
  exact ⟨rfl,Or.inl (div_ne_zero ht (by norm_num))⟩

def origin (t : ℚ) (ht : t ≠ 0) : (levelThree t).toAffine.Point :=
  .some 0 0 (levelThree_origin_nonsingular t ht)

theorem origin_double (t : ℚ) (ht : t ≠ 0) :
    origin t ht + origin t ht = -origin t ht := by
  have hn : (0:ℚ) ≠ (levelThree t).toAffine.negY 0 0 := by
    simp [levelThree,Affine.negY,ht]
  have hs : (levelThree t).toAffine.slope 0 0 0 0 = 0 := by
    rw [Affine.slope_of_Y_ne rfl hn]
    simp [levelThree]
  unfold origin
  rw [Affine.Point.add_self_of_Y_ne' hn]
  congr 1
  simp only [Affine.addX,Affine.negAddY,hs]
  simp [levelThree]

theorem origin_order_three (t : ℚ) (ht : t ≠ 0) :
    addOrderOf (origin t ht) = 3 := by
  have h3 : 3 • origin t ht = 0 := by
    rw [show (3:ℕ) = 2+1 by decide,add_nsmul,two_nsmul,one_nsmul,origin_double,neg_add_cancel]
  have hn : origin t ht ≠ 0 :=
    Affine.Point.some_ne_zero (levelThree_origin_nonsingular t ht)
  exact addOrderOf_eq_prime (p := 3) h3 hn

instance : Fact (Nat.Prime 181) := ⟨by decide⟩

def curve181 : WeierstrassCurve (ZMod 181) :=
  {a₁ := 3,a₂ := 0,a₃ := 2,a₄ := 0,a₆ := 0}

theorem curve181_discriminant_nonzero : curve181.Δ ≠ 0 := by
  norm_num [curve181,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide

instance : curve181.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr curve181_discriminant_nonzero⟩

abbrev Affine181 := {xy : ZMod 181 × ZMod 181 //
  xy.2^2+3*xy.1*xy.2+2*xy.2=xy.1^3}

def affinePointEquiv : {xy : ZMod 181 × ZMod 181 //
    curve181.toAffine.Equation xy.1 xy.2} ≃ Affine181 :=
  Equiv.subtypeEquivProp (by
    funext xy
    apply propext
    simp [Affine181,Affine.equation_iff,curve181])

def actualPointEquiv : curve181.toAffine.Point ≃ Option Affine181 :=
  (curve181.toAffine.pointEquiv).trans (affinePointEquiv.optionCongr)

theorem affine181_card : Nat.card Affine181 = 197 := by
  unfold Affine181
  rw [Nat.card_eq_fintype_card]
  decide

theorem actual_count181 : Nat.card curve181.toAffine.Point = 198 := by
  rw [Nat.card_congr actualPointEquiv]
  unfold Affine181
  rw [Nat.card_eq_fintype_card]
  decide

theorem actual_trace181 : (181:ℤ)+1-(Nat.card curve181.toAffine.Point : ℤ) = -16 := by
  rw [actual_count181]
  norm_num

end
end PaperIII.ActualEllipticCertificates
