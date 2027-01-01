import PaperIII.LevelFiveCoefficientRealization
import PaperIII.ActualEllipticCertificates
import Mathlib.Data.Rat.Sqrt

-- Terminal cases and thin sets | 1.3, 7.4, 7.5, 7.6, 7.7, 7.11, 7.12, 7.13
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Terminal
open NumberField ManuscriptFields ActualLevelFiveResidue LevelFiveCoefficientRealization
noncomputable section
attribute [local instance] Ideal.Quotient.field
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

-- Lemma 7.5, the actual change of variables on affine points.
def bcmCurveEquiv {K : Type*} [Field K] (μ : K) (hμ : μ ≠ 0) :
    {p : K × K // p.2^2 + p.1*p.2 + p.2 = μ*p.1^3} ≃
    {p : K × K // p.2^2 + p.1*p.2 + μ*p.2 = p.1^3} where
  toFun p := ⟨(μ*p.val.1, μ*p.val.2),by
    dsimp only
    linear_combination μ^2 * p.property⟩
  invFun p := ⟨(p.val.1/μ,p.val.2/μ),by
    dsimp only
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ)
    calc
      _ = p.val.2^2 + p.val.1*p.val.2 + μ*p.val.2 := by field_simp <;> ring
      _ = p.val.1^3 := p.property
      _ = _ := by field_simp <;> ring⟩
  left_inv p := by
    apply Subtype.ext
    simp [hμ]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change μ * (p.val.1 / μ) = p.val.1
      rw [mul_comm μ, div_mul_cancel₀ _ hμ]
    · change μ * (p.val.2 / μ) = p.val.2
      rw [mul_comm μ, div_mul_cancel₀ _ hμ]

theorem bcm_affine_card {K : Type*} [Field K] (μ : K) (hμ : μ ≠ 0) :
    Nat.card {p : K × K // p.2^2 + p.1*p.2 + p.2 = μ*p.1^3} =
    Nat.card {p : K × K // p.2^2 + p.1*p.2 + μ*p.2 = p.1^3} :=
  Nat.card_congr (bcmCurveEquiv μ hμ)

-- The equality with the generated trace field and dense good-place
-- formulas must come from the geometric system. No descent is postulated.
theorem five_field_and_residue {I : Type*} {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] (m : ℕ)
    (A : ∀ i, MulChar (F i) (full 5)) (t : ∀ i, F i)
    (ho : ∀ i, orderOf (A i) = 5) (ht : ∀ i, t i ≠ 0)
    (a : I → Qbar) (ha : ∀ i, a i = (↑(actualEulerT ((A i)^m) (t i) : full 5) : Qbar))
    (E : IntermediateField ℚ Qbar) [NumberField E]
    (gen : E = IntermediateField.adjoin ℚ (Set.range a))
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver primeThree]
    {L : Type*} [Field L] [Fintype L] [Algebra ((𝓞 E) ⧸ P) L]
    [FiniteDimensional ((𝓞 E) ⧸ P) L] [IsGalois ((𝓞 E) ⧸ P) L]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) L)
    (hr : Continuous r) (hirr : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (S : Set (Qbar ≃ₐ[real 5] Qbar)) (hd : Dense (DenseFrobeniusPromotion.conjugates S))
    (hu : ∀ g ∈ S, ∃ x : 𝓞 E,
      algebraMap ((𝓞 E) ⧸ P) L (Ideal.Quotient.mk P x) = (r g).trace) :
    E ≤ real 5 ∧
    (Nat.card ((𝓞 E) ⧸ P) = 3 ∨ Nat.card ((𝓞 E) ⧸ P) = 9) ∧
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L))
      (s : (Qbar ≃ₐ[real 5] Qbar) →* Matrix (Fin 2) (Fin 2) ((𝓞 E) ⧸ P)),
      ∀ g, (s g).map (algebraMap ((𝓞 E) ⧸ P) L) =
        LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
  have he : E ≤ real 5 := gen.le.trans (algebraic_traces_in_real_field m A t ho ht a ha)
  exact ⟨he,residue_card_of_trace_containment E he P,
    level_five_residue_realization P r hr hirr S hd hu⟩

end
end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
noncomputable section

-- Reuse the actual Weierstrass point interface from ActualEllipticCertificates.
-- This is a uniform finite-field point count, not a claimed Galois trace theorem.
def bcmWeierstrass {K : Type*} [Field K] (μ : K) : WeierstrassCurve K :=
  {a₁ := 1, a₂ := 0, a₃ := μ, a₄ := 0, a₆ := 0}

theorem bcm_discriminant {K : Type*} [Field K] (μ : K) :
    (bcmWeierstrass μ).Δ = μ^3 * (1 - 27*μ) := by
  simp only [bcmWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

-- The point at infinity is included by the genuine Mathlib point equivalence.
-- The hypotheses express exactly the nonvanishing discriminant and scaling.
theorem bcm_actual_point_card {K : Type*} [Field K] [Fintype K]
    (μ : K) (hμ : μ ≠ 0) (hdisc : 1 - 27*μ ≠ 0) :
    Nat.card (bcmWeierstrass μ).toAffine.Point =
      Nat.card {p : K × K // p.2^2 + p.1*p.2 + p.2 = μ*p.1^3} + 1 := by
  classical
  letI : (bcmWeierstrass μ).IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero,bcm_discriminant]
    exact mul_ne_zero (pow_ne_zero _ hμ) hdisc
  let e : {p : K × K // (bcmWeierstrass μ).toAffine.Equation p.1 p.2} ≃
      {p : K × K // p.2^2 + p.1*p.2 + μ*p.2 = p.1^3} :=
    Equiv.subtypeEquivProp (by
      funext p
      apply propext
      simp [Affine.equation_iff,bcmWeierstrass])
  let e' := ((bcmWeierstrass μ).toAffine.pointEquiv).trans
      ((e.trans (bcmCurveEquiv μ hμ).symm).optionCongr)
  rw [Nat.card_congr e']
  simp [Nat.card_eq_fintype_card]

end
end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
noncomputable section

-- The actual terminal model at t/27, excluding precisely the singular
-- parameters and the characteristic where this parameterization is undefined.
theorem bcm_parameter_point_card {K : Type*} [Field K] [Fintype K]
    (t : K) (h27 : (27 : K) ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (bcmWeierstrass (t/27)).Δ = (t/27)^3 * (1-t) ∧
    Nat.card (bcmWeierstrass (t/27)).toAffine.Point =
      Nat.card {p : K × K // p.2^2 + p.1*p.2 + p.2 = (t/27)*p.1^3} + 1 := by
  have hm : (27 : K) * (t/27) = t := by
    rw [mul_comm, div_mul_cancel₀ _ h27]
  constructor
  · rw [bcm_discriminant, hm]
  · exact bcm_actual_point_card (t/27) (div_ne_zero ht h27)
      (by rw [hm]; exact sub_ne_zero.mpr (Ne.symm ht1))

end
end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
noncomputable section

-- Generalize the verified rational origin_order_three argument in
-- ActualEllipticCertificates to every nonsingular finite-field fibre.
-- This gives a necessary congruence on the actual terminal point count.
theorem bcm_point_card_dvd_three {K : Type*} [Field K] [Fintype K]
    (μ : K) (hμ : μ ≠ 0) (hdisc : 1 - 27*μ ≠ 0) :
    3 ∣ Nat.card (bcmWeierstrass μ).toAffine.Point := by
  classical
  letI : (bcmWeierstrass μ).IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero,bcm_discriminant]
    exact mul_ne_zero (pow_ne_zero _ hμ) hdisc
  have hP : (bcmWeierstrass μ).toAffine.Nonsingular 0 0 := by
    rw [Affine.nonsingular_zero]
    exact ⟨rfl,Or.inl hμ⟩
  let P : (bcmWeierstrass μ).toAffine.Point := .some 0 0 hP
  have hn : (0 : K) ≠ (bcmWeierstrass μ).toAffine.negY 0 0 := by
    simp [bcmWeierstrass,Affine.negY,hμ]
  have hs : (bcmWeierstrass μ).toAffine.slope 0 0 0 0 = 0 := by
    rw [Affine.slope_of_Y_ne rfl hn]
    simp [bcmWeierstrass]
  have hdouble : P + P = -P := by
    dsimp only [P]
    rw [Affine.Point.add_self_of_Y_ne' hn]
    congr 1
    simp only [Affine.addX,Affine.negAddY,hs]
    simp [bcmWeierstrass]
  have h3 : 3 • P = 0 := by
    rw [show (3:ℕ) = 2+1 by decide,add_nsmul,two_nsmul,one_nsmul,hdouble,neg_add_cancel]
  have hnP : P ≠ 0 := Affine.Point.some_ne_zero hP
  have horder : addOrderOf P = 3 := addOrderOf_eq_prime (p := 3) h3 hnP
  rw [← horder]
  exact addOrderOf_dvd_natCard P

end
end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxHeartbeats 2000000 in
/-- The actual Mathlib Weierstrass point counts of the two quarter-point
level-three terminal curves at the good primes 5 and 7.  Here
μ = t/27, so the two coefficients are 1/108 and 3/108.
The counts include the point at infinity and use the already verified
BCM point comparison.  They give ordinary Frobenius traces (3,-1) and
(-3,-1), respectively; the CM exclusion still needs the arithmetic
Frobenius/endomorphism comparison. -/
theorem quarter_terminal_point_counts :
    Nat.card (bcmWeierstrass ((1 : ZMod 5)/108)).toAffine.Point = 3 ∧
    Nat.card (bcmWeierstrass ((1 : ZMod 7)/108)).toAffine.Point = 9 ∧
    Nat.card (bcmWeierstrass ((3 : ZMod 5)/108)).toAffine.Point = 9 ∧
    Nat.card (bcmWeierstrass ((3 : ZMod 7)/108)).toAffine.Point = 9 := by
  have h5 : (108 : ZMod 5) ≠ 0 := by decide +kernel
  have h7 : (108 : ZMod 7) ≠ 0 := by decide +kernel
  rw [show (1 : ZMod 5)/108 = 2 from (div_eq_iff h5).2 (by decide +kernel),
      show (1 : ZMod 7)/108 = 5 from (div_eq_iff h7).2 (by decide +kernel),
      show (3 : ZMod 5)/108 = 1 from (div_eq_iff h5).2 (by decide +kernel),
      show (3 : ZMod 7)/108 = 1 from (div_eq_iff h7).2 (by decide +kernel)]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [bcm_actual_point_card _ (by decide +kernel) (by decide +kernel),
      Nat.card_eq_fintype_card]
    decide +kernel

end
end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- For each quarter-point terminal curve, the two actual finite-field
point counts produce Frobenius discriminants which cannot lie in the
same rational squareclass. The link with ordinary reduction and a
characteristic-zero CM endomorphism field is a separate obligation. -/
theorem quarter_terminal_no_common_squareclass :
    let D5 (μ : ZMod 5) : ℚ :=
      (6 - (Nat.card (bcmWeierstrass μ).toAffine.Point : ℚ))^2 - 20
    let D7 (μ : ZMod 7) : ℚ :=
      (8 - (Nat.card (bcmWeierstrass μ).toAffine.Point : ℚ))^2 - 28
    (¬ ∃ d u v : ℚ, D5 (1/108) = d*u^2 ∧ D7 (1/108) = d*v^2) ∧
    (¬ ∃ d u v : ℚ, D5 (3/108) = d*u^2 ∧ D7 (3/108) = d*v^2) := by
  dsimp only
  obtain ⟨h1,h2,h3,h4⟩ := quarter_terminal_point_counts
  rw [h1,h2,h3,h4]
  have hn : ¬ IsSquare (11/27 : ℚ) := by decide +kernel
  have aux : ¬ ∃ d u v : ℚ, (-11 : ℚ) = d*u^2 ∧ (-27 : ℚ) = d*v^2 := by
    rintro ⟨d,u,v,hu,hv⟩
    have hd : d ≠ 0 := by
      intro he
      rw [he,zero_mul] at hv
      norm_num at hv
    have hv0 : v ≠ 0 := by
      intro he
      rw [he] at hv
      norm_num at hv
    apply hn
    refine ⟨u/v,?_⟩
    calc
      (11/27 : ℚ) = (-11)/(-27) := by norm_num
      _ = (d*u^2)/(d*v^2) := by rw [← hu,← hv]
      _ = (u/v)*(u/v) := by field_simp <;> ring
  constructor
  · intro h
    apply aux
    norm_num at h
    obtain ⟨d, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
    exact ⟨d, u, v, hu, hv⟩
  · intro h
    apply aux
    norm_num at h
    obtain ⟨d, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
    exact ⟨d, u, v, hu, hv⟩

end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual quarter-terminal reductions are nonsingular and their
point-count traces are nonzero in the residue field. These are the
numerical hypotheses for the ordinary-reduction criterion, not a
formalization of that criterion or of endomorphism specialization. -/
theorem quarter_terminal_nonsingular_trace_test :
    (bcmWeierstrass ((1 : ZMod 5)/108)).Δ ≠ 0 ∧
    (bcmWeierstrass ((1 : ZMod 7)/108)).Δ ≠ 0 ∧
    (bcmWeierstrass ((3 : ZMod 5)/108)).Δ ≠ 0 ∧
    (bcmWeierstrass ((3 : ZMod 7)/108)).Δ ≠ 0 ∧
    (6 - (Nat.card (bcmWeierstrass ((1 : ZMod 5)/108)).toAffine.Point : ZMod 5)) ≠ 0 ∧
    (8 - (Nat.card (bcmWeierstrass ((1 : ZMod 7)/108)).toAffine.Point : ZMod 7)) ≠ 0 ∧
    (6 - (Nat.card (bcmWeierstrass ((3 : ZMod 5)/108)).toAffine.Point : ZMod 5)) ≠ 0 ∧
    (8 - (Nat.card (bcmWeierstrass ((3 : ZMod 7)/108)).toAffine.Point : ZMod 7)) ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := quarter_terminal_point_counts
  rw [h1,h2,h3,h4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try rw [bcm_discriminant]
    decide +kernel

end PaperIII.Terminal


namespace PaperIII.Terminal
open WeierstrassCurve

/-- Integral model of the terminal curve at t=a/4.
The coordinate change x = X/108^2, y = Y/108^3 recovers the
rational model with a₃ = a/108. -/
def quarterIntegralModel (a : ℤ) : WeierstrassCurve ℤ :=
  {a₁ := 108, a₂ := 0, a₃ := a * 108^2, a₄ := 0, a₆ := 0}

/-- Actual admissible change of Weierstrass variables, over characteristic
zero and over every residue field where 108 is a unit. This supplies the
model comparison for the good-reduction point calculations, rather than
assuming that the rational coefficients can be reduced. -/
theorem quarter_integral_model_change (a : ℤ) {K : Type*} [Field K]
    (h108 : (108 : K) ≠ 0) :
    ∃ C : VariableChange K,
      C • (quarterIntegralModel a).map (Int.castRingHom K) =
        bcmWeierstrass ((a : K)/108) := by
  let u : Kˣ := Units.mk0 108 h108
  refine ⟨{u := u, r := 0, s := 0, t := 0}, ?_⟩
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp [quarterIntegralModel, bcmWeierstrass, u, div_eq_mul_inv] <;>
    field_simp <;> ring

set_option maxRecDepth 4096 in
/-- The integral models at the two quarter points have unit discriminant
at 5 and 7. This is the actual good-reduction model test; the comparison
with the characteristic-zero endomorphism field is still separate. -/
theorem quarter_integral_model_good_reduction (a : ℤ)
    (ha : a = 1 ∨ a = 3) :
    ((quarterIntegralModel a).map (Int.castRingHom (ZMod 5))).Δ ≠ 0 ∧
    ((quarterIntegralModel a).map (Int.castRingHom (ZMod 7))).Δ ≠ 0 := by
  rcases ha with rfl | rfl <;> constructor <;> decide +kernel

end PaperIII.Terminal

namespace PaperIII.Terminal
open WeierstrassCurve
noncomputable section

local instance : (bcmWeierstrass ((1 : ℚ)/108)).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, bcm_discriminant]
  norm_num

local instance : (bcmWeierstrass ((3 : ℚ)/108)).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, bcm_discriminant]
  norm_num

/-- Exact Mathlib j-invariants of the quarter-point terminal elliptic
curves and exclusion from the thirteen rational singular moduli.
The completeness of the CM list is the separate classical class-number-one
theorem, not an assumption or a formalized theorem of this declaration.
List reference: Bilu, Luca and Pizarro-Madariaga, arXiv:1503.08378, Table 1. -/
theorem quarter_terminal_j_excludes_rational_CM_list :
    let j₁ := (bcmWeierstrass ((1 : ℚ)/108)).j
    let j₃ := (bcmWeierstrass ((3 : ℚ)/108)).j
    let cm : List ℚ :=
      [0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
       -12288000, 16581375, -884736000, -147197952000, -262537412640768000]
    j₁ = 790272 ∧ j₃ = 6912 ∧ j₁ ∉ cm ∧ j₃ ∉ cm := by
  dsimp only
  have h₁ : (bcmWeierstrass ((1 : ℚ)/108)).j = 790272 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      bcm_discriminant]
    norm_num [bcmWeierstrass, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have h₃ : (bcmWeierstrass ((3 : ℚ)/108)).j = 6912 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
      bcm_discriminant]
    norm_num [bcmWeierstrass, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  rw [h₁, h₃]
  decide

end
end PaperIII.Terminal
