import PaperIII.Track06
import PaperIII.ManuscriptFields
import Mathlib.Tactic.LinearCombination
import PaperIII.FullOrthogonality
import PaperIII.MixedJacobi31

namespace PaperIII.Mixed31
noncomputable section
open scoped Classical
variable {F K : Type*} [Field F] [Fintype F] [Field K]

theorem paired_gauss (A C χ : MulChar F K) (ψ : AddChar F K)
    (hp : ψ.IsPrimitive) (hq : (Fintype.card F : K) ≠ 0)
    (hne : A ≠ C) (ha : A (-1) = 1) (hc : C (-1) = 1) :
    jacobiSum (A*χ) (C⁻¹*χ⁻¹) * jacobiSum (A⁻¹*χ) (C*χ⁻¹) =
      (gaussSum (A*χ) ψ * gaussSum (A⁻¹*χ) ψ *
       gaussSum (C⁻¹*χ⁻¹) ψ * gaussSum (C*χ⁻¹) ψ) / (Fintype.card F : K) := by
  have hd : A*C⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.mp e)
  have e₁ : A*χ*(C⁻¹*χ⁻¹) = A*C⁻¹ := by
    rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
  have e₂ : A⁻¹*χ*(C*χ⁻¹) = (A*C⁻¹)⁻¹ := by
    rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, mul_comm]
  have hd' : (A*C⁻¹)⁻¹ ≠ 1 := by
    intro h
    apply hd
    have h' := congrArg (fun z : MulChar F K => z⁻¹) h
    simpa only [inv_inv, inv_one] using h'
  have hsign : (A*C⁻¹) (-1) = 1 := by
    rw [MulChar.mul_apply, MulChar.inv_apply', inv_neg_one, ha, hc, one_mul]
  rw [jacobi_product_nontrivial _ _ ψ hq hp (show A*χ*(C⁻¹*χ⁻¹) ≠ 1 by rw [e₁]; exact hd),
      jacobi_product_nontrivial _ _ ψ hq hp (show A⁻¹*χ*(C*χ⁻¹) ≠ 1 by rw [e₂]; exact hd'),
      e₁,e₂,div_mul_div_comm,gauss_reflection_actual _ ψ hd hp,hsign,one_mul]
  ring

theorem mixed_denominator (A C : MulChar F K) (ψ : AddChar F K)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hne : A ≠ C)
    (ha : A (-1) = 1) (hc : C (-1) = 1) :
    gaussSum A ψ * gaussSum A⁻¹ ψ * gaussSum C ψ * gaussSum C⁻¹ ψ =
      (Fintype.card F : K) * (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) := by
  rw [mul_assoc (gaussSum A ψ * gaussSum A⁻¹ ψ)]
  by_cases hA : A = 1
  · have hC : C ≠ 1 := fun h => hne (hA.trans h.symm)
    rw [gauss_reflection_actual C ψ hC hp,hc,hA,inv_one,gauss_trivial_factor ψ hψ]
    simp
  rw [gauss_reflection_actual A ψ hA hp,ha,one_mul]
  by_cases hC : C = 1
  · rw [hC,inv_one,gauss_trivial_factor ψ hψ]
    simp
  rw [gauss_reflection_actual C ψ hC hp,hc,one_mul,if_pos ⟨hA,hC⟩]

-- No exceptional Fourier indices are removed.
theorem mixedEuler_jacobi [Fintype (MulChar F K)]
    (A C : MulChar F K) (ψ : AddChar F K) (t : F)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    (hne : A ≠ C) (ha : A (-1) = 1) (hc : C (-1) = 1) :
    mixedEuler A C ψ t =
      (∑ χ : MulChar F K, jacobiSum (A*χ) (C⁻¹*χ⁻¹) *
       jacobiSum (A⁻¹*χ) (C*χ⁻¹) * χ t) / (1-(Fintype.card F : K)) := by
  have scale : (if A ≠ 1 ∧ C ≠ 1 then (Fintype.card F : K) else 1) ≠ 0 := by
    split
    · exact hq
    · exact one_ne_zero
  unfold mixedEuler
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : K => z / (1-(Fintype.card F : K)))
  apply Finset.sum_congr rfl
  intro χ _
  rw [paired_gauss A C χ ψ hp hq hne ha hc, mixed_denominator A C ψ hp hψ hne ha hc]
  field_simp [scale,hq] <;> ring

-- Expand both Jacobi sums before interchanging the two finite sums.
theorem pair_expansion (A C χ : MulChar F K) (t : F) :
    jacobiSum (A*χ) (C⁻¹*χ⁻¹) * jacobiSum (A⁻¹*χ) (C*χ⁻¹) * χ t =
    ∑ p : F × F, (A (p.1/p.2) * C ((1-p.2)/(1-p.1))) *
      (χ⁻¹ (((1-p.1)*(1-p.2))/(p.1*p.2)) * χ t) := by
  unfold jacobiSum
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  simp only [MulChar.mul_apply, MulChar.inv_apply', div_eq_mul_inv, mul_inv_rev,
    inv_inv, map_mul]
  ring

variable [Fintype (MulChar F K)] [HasEnoughRootsOfUnity K (Monoid.exponent Fˣ)]

theorem pair_orthogonality (A C : MulChar F K) (t : F) (ht : t ≠ 0) (x y : F) :
    (∑ χ : MulChar F K, (A (x/y) * C ((1-y)/(1-x))) *
      (χ⁻¹ (((1-x)*(1-y))/(x*y)) * χ t)) =
      if x ≠ 0 ∧ 1-x ≠ 0 ∧ t*x*y = (1-x)*(1-y) then
        A (x/y) * C ((1-y)/(1-x)) * ((Fintype.card F : K)-1) else 0 := by
  rw [← Finset.mul_sum, full_character_orthogonality t ht]
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  by_cases ho : 1-x = 0
  · simp [ho, MulChar.map_zero]
  by_cases hy : y = 0
  · simp [hy, MulChar.map_zero]
  have he : (1-x)*(1-y)/(x*y) = t ↔ t*x*y = (1-x)*(1-y) := by
    rw [div_eq_iff (mul_ne_zero hx hy), ← mul_assoc, eq_comm]
  simp [he, hx, ho, mul_ite]

theorem mixedEuler_open [CharZero K] (A C : MulChar F K) (ψ : AddChar F K)
    (t : F) (ht : t ≠ 0) (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hne : A ≠ C) (n m : ℕ) (hn : Odd n) (hm : Odd m) (ha : A^n = 1) (hc : C^m = 1) :
    mixedEuler A C ψ t =
    -(∑ u : JacobiParameter t, A (u.val*(1-t*u.val)/(1-u.val)) *
      C (t*u.val*(1-u.val)/(1-t*u.val))) := by
  have hq : (Fintype.card F : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (1 : K) ≠ (Fintype.card F : K) := by
    exact_mod_cast (ne_of_lt (Fintype.one_lt_card (α := F)))
  rw [mixedEuler_jacobi A C ψ t hp hψ hq hne
        (odd_order_character_neg_one A n hn ha) (odd_order_character_neg_one C m hm hc),
      ← jacobi_character_sum t A C n m hn hm ha hc]
  apply (div_eq_iff (sub_ne_zero.mpr h1)).2
  simp_rw [pair_expansion]
  rw [Finset.sum_comm]
  simp_rw [pair_orthogonality A C t ht]
  let P := fun p : F × F => p.1 ≠ 0 ∧ 1-p.1 ≠ 0 ∧ t*p.1*p.2 = (1-p.1)*(1-p.2)
  let w := fun p : F × F => A (p.1/p.2) * C ((1-p.2)/(1-p.1))
  letI : DecidablePred P := fun x => by unfold P; infer_instance
  have hs := Finset.sum_subtype (p := P) (F := inferInstanceAs (Fintype (JacobiPoint t)))
    (Finset.univ.filter P)
    (by intro x; simp) (fun x => w x * ((Fintype.card F : K)-1))
  rw [Finset.sum_filter] at hs
  refine hs.trans ?_
  rw [← Finset.sum_mul]
  change (∑ p : JacobiPoint t, w p.val) * ((Fintype.card F : K)-1) =
    -(∑ p : JacobiPoint t, w p.val) * (1-(Fintype.card F : K))
  ring

variable {R k : Type*} [CommRing R] [Field k]

def integralEuler (A C : MulChar F R) (t : F) : R :=
  -(∑ u : JacobiParameter t, A (u.val*(1-t*u.val)/(1-u.val)) *
    C (t*u.val*(1-u.val)/(1-t*u.val)))

theorem map_integralEuler (f : R →+* k) (A C : MulChar F R) (t : F) :
    f (integralEuler A C t) = integralEuler (A.ringHomComp f) (C.ringHomComp f) t := by
  simp only [integralEuler, map_neg, map_sum, map_mul, MulChar.ringHomComp_apply]

theorem reduce_ratio (red : R →+* k) (p a : ℕ) [Fact p.Prime] [CharP k p]
    (A B : MulChar F R) (h : (B*A⁻¹)^(p^a) = 1) :
    B.ringHomComp red = A.ringHomComp red := by
  have he : (B*A⁻¹).ringHomComp red = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.one_apply_coe]
    apply primePowerRoot_eq_one p a
    rw [← MulChar.pow_apply_coe, MulChar.ringHomComp_pow, h,
      MulChar.ringHomComp_one, MulChar.one_apply_coe]
  rw [MulChar.ringHomComp_mul, ← MulChar.ringHomComp_inv] at he
  exact mul_inv_eq_one.mp he

-- Give integral representatives of both normalized Gauss sums and
-- compare them under any residue map of the requested characteristic.
theorem mixedEuler_congruence [CharZero K] (ι : R →+* K) (red : R →+* k)
    (p a b : ℕ) [Fact p.Prime] [CharP k p]
    (A C B D : MulChar F R) (ψ : AddChar F K) (t : F) (ht : t ≠ 0)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hne : A.ringHomComp ι ≠ C.ringHomComp ι)
    (hne' : B.ringHomComp ι ≠ D.ringHomComp ι)
    (n m r s : ℕ) (hn : Odd n) (hm : Odd m) (hr : Odd r) (hs : Odd s)
    (ha : A^n = 1) (hc : C^m = 1) (hb : B^r = 1) (hd : D^s = 1)
    (hab : (B*A⁻¹)^(p^a) = 1) (hcd : (D*C⁻¹)^(p^b) = 1) :
    mixedEuler (A.ringHomComp ι) (C.ringHomComp ι) ψ t = ι (integralEuler A C t) ∧
    mixedEuler (B.ringHomComp ι) (D.ringHomComp ι) ψ t = ι (integralEuler B D t) ∧
    red (integralEuler A C t) = red (integralEuler B D t) := by
  have liftPow (X : MulChar F R) (d : ℕ) (h : X^d = 1) : X.ringHomComp ι ^ d = 1 := by
    rw [MulChar.ringHomComp_pow, h, MulChar.ringHomComp_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_integralEuler]
    exact mixedEuler_open _ _ ψ t ht hp hψ hne n m hn hm (liftPow A n ha) (liftPow C m hc)
  · rw [map_integralEuler]
    exact mixedEuler_open _ _ ψ t ht hp hψ hne' r s hr hs (liftPow B r hb) (liftPow D s hd)
  · rw [map_integralEuler, map_integralEuler, reduce_ratio red p a A B hab,
        reduce_ratio red p b C D hcd]

end
end PaperIII.Mixed31

namespace PaperIII.Mixed31
open scoped Classical

-- Definition 2.1, including the two cases of one trivial character.
theorem effective_jacobi_quotient {F K : Type*} [Field F] [Fintype F] [Field K]
    [CharZero K] (A C : MulChar F K) (ψ : AddChar F K)
    (hp : ψ.IsPrimitive) (hψ : ψ ≠ 1) (hne : A ≠ C)
    (n m : ℕ) (hn : Odd n) (hm : Odd m) (ha : A^n = 1) (hc : C^m = 1) :
    (gaussSum A⁻¹ ψ * gaussSum A ψ * gaussSum C⁻¹ ψ * gaussSum C ψ) /
      (gaussSum (A*C⁻¹) ψ * gaussSum (A⁻¹*C) ψ) =
      (Fintype.card F : K) ^ (if A ≠ 1 ∧ C ≠ 1 then 1 else 0 : ℕ) := by
  have sa := odd_order_character_neg_one A n hn ha
  have sc := odd_order_character_neg_one C m hm hc
  have hd : A*C⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  have hsign : (A*C⁻¹) (-1) = 1 := by
    rw [MulChar.mul_apply,MulChar.inv_apply',inv_neg_one,sa,sc,one_mul]
  have hq : (Fintype.card F : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnum := mixed_denominator A C ψ hp hψ hne sa sc
  have hden : gaussSum (A*C⁻¹) ψ * gaussSum (A⁻¹*C) ψ = (Fintype.card F : K) := by
    rw [show A⁻¹*C = (A*C⁻¹)⁻¹ by rw [mul_inv_rev,inv_inv,mul_comm],
        gauss_reflection_actual _ ψ hd hp,hsign,one_mul]
  rw [hden,div_eq_iff hq]
  calc
    _ = gaussSum A ψ * gaussSum A⁻¹ ψ * gaussSum C ψ * gaussSum C⁻¹ ψ := by ring
    _ = _ := by rw [hnum]; by_cases h : A ≠ 1 ∧ C ≠ 1 <;> simp [h]

-- Continuity fixes the global sign and the character on the entire group.
theorem jacobi_dense_identification {G K : Type*} [Group G] [TopologicalSpace G]
    [Field K] [CharZero K] [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    (J ε : G →* Kˣ) (d : ℕ) (S : Set G) (hS : Dense S)
    (hJ : Continuous (fun g => (J g : K)))
    (hε : Continuous (fun g => (((ε g)⁻¹ : Kˣ) : K)^d))
    (good : ∀ g ∈ S, (J g : K) = (((ε g)⁻¹ : Kˣ) : K)^d) :
    J = (ε⁻¹)^d ∧ ¬ (∀ g ∈ S, (J g : K) = -((((ε g)⁻¹ : Kˣ) : K)^d)) := by
  have all (g : G) : (J g : K) = (((ε g)⁻¹ : Kˣ) : K)^d :=
    (closure_minimal (show S ⊆ {g | (J g : K) = (((ε g)⁻¹ : Kˣ) : K)^d} from
      fun x hx => good x hx) (isClosed_eq hJ hε)) (hS g)
  constructor
  · apply MonoidHom.ext
    intro g
    apply Units.ext
    rw [MonoidHom.pow_apply,MonoidHom.inv_apply,Units.val_pow_eq_pow_val]
    exact all g
  · intro bad
    have h := closure_minimal (show S ⊆ {g | (J g : K) = -((((ε g)⁻¹ : Kˣ) : K)^d)} from
      fun x hx => bad x hx) (isClosed_eq hJ hε.neg) (hS (1:G))
    change (J 1 : K) = -((((ε 1)⁻¹ : Kˣ) : K)^d) at h
    norm_num at h

end PaperIII.Mixed31

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius EulerCharacterCohomologyAction
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] (N m : ℕ) (t : F)

theorem root_galois_mul (σ τ : Ω ≃ₐ[F] Ω) :
    (rootCoefficientMap F Ω N m t σ).comp (rootCoefficientMap F Ω N m t τ) =
      rootCoefficientMap F Ω N m t (σ*τ) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,rootCoefficient_of]
    have h : (a.map τ.toRingHom).map σ.toRingHom = a.map (σ*τ).toRingHom := by
      ext i
      rw [Polynomial.coeff_map,Polynomial.coeff_map,Polynomial.coeff_map]
      rfl
    rw [h]
  · simp only [RingHom.comp_apply,rootCoefficient_root]

theorem open_galois_mul (σ τ : Ω ≃ₐ[F] Ω) :
    (openCoefficientMap F Ω N m t σ).comp (openCoefficientMap F Ω N m t τ) =
      openCoefficientMap F Ω N m t (σ*τ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m (algebraMap F Ω t)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, openCoefficient_base]
  exact congrArg (algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t)))
    (RingHom.congr_fun (root_galois_mul F Ω N m t σ τ) x)

-- Over a field containing the deck roots each coefficient automorphism
-- acts on the same summand of the geometric cohomology.
def euler_galois_hom
    (fix : ∀ σ : Ω ≃ₐ[F] Ω, ∀ z : rootsOfUnity N Ω, σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)) :
    (Ω ≃ₐ[F] Ω) →* DeckCentralizer (branchFreeScheme N m (algebraMap F Ω t))
      (openDeckAut N m (algebraMap F Ω t)) := by
  let f := fun σ : Ω ≃ₐ[F] Ω => centralizingAut F Ω N m t σ (fix σ)
  have hm (σ τ : Ω ≃ₐ[F] Ω) : f (σ*τ) = f σ * f τ := by
    apply Subtype.ext
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t (σ*τ))) =
      Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) ≫
        Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t τ))
    rw [spec_comp,open_galois_mul]
  exact { toFun := f, map_mul' := hm, map_one' := by
            have h : f 1 * f 1 = f 1 * 1 := by rw [← hm,one_mul,mul_one]
            exact mul_left_cancel h }

def open_euler_representation
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N Ω)]
    (chi : rootsOfUnity N Ω →* Lˣ)
    (hcard : (Fintype.card (rootsOfUnity N Ω) : L) ≠ 0)
    (fix : ∀ σ : Ω ≃ₐ[F] Ω, ∀ z : rootsOfUnity N Ω, σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)) :
    Representation L (Ω ≃ₐ[F] Ω)
      (EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m (algebraMap F Ω t))
        ell L (openDeckAut N m (algebraMap F Ω t)) chi) :=
  (characterRepresentation (branchFreeScheme N m (algebraMap F Ω t)) ell L
    (openDeckAut N m (algebraMap F Ω t)) chi hcard).comp (euler_galois_hom F Ω N m t fix)

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open ActualEulerGeneralDeck EulerPrimitiveFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω]
  {N : ℕ} [NeZero N] {ζ : F}

theorem deck_scalar_lift (hζ : IsPrimitiveRoot ζ N) (z : rootsOfUnity N Ω) :
    ∃ u : F, algebraMap F Ω u = ((z : Ωˣ) : Ω) := by
  have hz : ((z : Ωˣ) : Ω)^N = 1 := by
    exact (mem_rootsOfUnity' N (z : Ωˣ)).mp z.property
  obtain ⟨i,_,hi⟩ := (hζ.map_of_injective (algebraMap F Ω).injective).eq_pow_of_pow_eq_one hz
  exact ⟨ζ^i,by rw [map_pow]; exact hi⟩

theorem split_deck_fixed (hζ : IsPrimitiveRoot ζ N) (σ : Ω ≃ₐ[F] Ω)
    (z : rootsOfUnity N Ω) : σ ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω) := by
  obtain ⟨u,hu⟩ := deck_scalar_lift Ω hζ z
  rw [← hu]
  exact σ.commutes u

-- Descend the actual geometric roots and transport them to the coefficient field.
theorem faithful_deck_character (hζ : IsPrimitiveRoot ζ N)
    {L : Type*} [Field L] (ι : F →+* L) :
    ∃ χ : rootsOfUnity N Ω →* Lˣ, Function.Injective χ ∧
      ∀ (z : rootsOfUnity N Ω) (u : F), algebraMap F Ω u = ((z : Ωˣ) : Ω) →
        (χ z : L) = ι u := by
  choose b hb using deck_scalar_lift Ω hζ
  have bmul (x y : rootsOfUnity N Ω) : b (x*y) = b x * b y := by
    apply (algebraMap F Ω).injective
    rw [hb,map_mul,hb,hb] <;> rfl
  have b1 : b 1 = 1 := by
    apply (algebraMap F Ω).injective
    rw [hb,map_one] <;> rfl
  let χ : rootsOfUnity N Ω →* Lˣ :=
    { toFun := fun x => ⟨ι (b x),ι (b x⁻¹),by rw [← map_mul,← bmul,mul_inv_cancel,b1,map_one],
        by rw [← map_mul,← bmul,inv_mul_cancel,b1,map_one]⟩
      map_one' := Units.ext (show ι (b 1) = 1 by rw [b1,map_one])
      map_mul' := fun x y => Units.ext (show ι (b (x*y)) = ι (b x) * ι (b y) by
        rw [bmul,map_mul]) }
  refine ⟨χ,?_,?_⟩
  · intro x y he
    have he' : ι (b x) = ι (b y) := congrArg (fun w : Lˣ => (w : L)) he
    exact Subtype.ext (Units.ext ((hb x).symm.trans
      ((congrArg (algebraMap F Ω) (ι.injective he')).trans (hb y))))
  · intro z u hu
    exact congrArg ι ((algebraMap F Ω).injective ((hb z).trans hu.symm))

def split_euler_action (hζ : IsPrimitiveRoot ζ N) (m : ℕ) (t : F)
    (ell : ℕ) [Fact ell.Prime] {L : Type*} [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N Ω)] (ι : F →+* L) :
    Representation L (Ω ≃ₐ[F] Ω)
      (EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m (algebraMap F Ω t))
        ell L (openDeckAut N m (algebraMap F Ω t)) (faithful_deck_character Ω hζ ι).choose) :=
  open_euler_representation F Ω N m t ell L (faithful_deck_character Ω hζ ι).choose
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (split_deck_fixed Ω hζ)

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] (N m : ℕ) (t : F)

-- Without a splitting assumption the deck transformation on the left
-- must be relabelled by the inverse coefficient automorphism.
theorem root_deck_transport (σ : Ω ≃ₐ[F] Ω) (z : rootsOfUnity N Ω) :
    (rootCoefficientMap F Ω N m t σ).comp
      (rootDeck N m (algebraMap F Ω t) (restrictRootsOfUnity σ.symm N z)) =
    (rootDeck N m (algebraMap F Ω t) z).comp (rootCoefficientMap F Ω N m t σ) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, rootDeck_of, rootCoefficient_of]
  · have hz : σ.toRingHom (((restrictRootsOfUnity σ.symm N z) : Ωˣ) : Ω) =
        ((z : Ωˣ) : Ω) := σ.apply_symm_apply _
    simp only [RingHom.comp_apply,rootDeck_root,rootCoefficient_root,map_mul,scale,
      rootCoefficient_of,Polynomial.map_C,hz]

theorem open_deck_transport (σ : Ω ≃ₐ[F] Ω) (z : rootsOfUnity N Ω) :
    (openCoefficientMap F Ω N m t σ).comp
      (openDeck N m (algebraMap F Ω t) (restrictRootsOfUnity σ.symm N z)) =
    (openDeck N m (algebraMap F Ω t) z).comp (openCoefficientMap F Ω N m t σ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator N m (algebraMap F Ω t)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, openCoefficient_base, openDeck_base]
  exact congrArg (algebraMap (RootRing N m (algebraMap F Ω t)) (openRootRing N m (algebraMap F Ω t)))
    (RingHom.congr_fun (root_deck_transport F Ω N m t σ z) x)

theorem geometric_deck_transport (σ : Ω ≃ₐ[F] Ω) (z : rootsOfUnity N Ω) :
    openDeckAut N m (algebraMap F Ω t) z * openCoefficientAut F Ω N m t σ =
      openCoefficientAut F Ω N m t σ *
        openDeckAut N m (algebraMap F Ω t) (restrictRootsOfUnity σ.symm N z) := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  change Spec.map (CommRingCat.ofHom (openDeck N m (algebraMap F Ω t) z)) ≫
      Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) =
    Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) ≫
      Spec.map (CommRingCat.ofHom
        (openDeck N m (algebraMap F Ω t) (restrictRootsOfUnity σ.symm N z)))
  rw [spec_comp,spec_comp,open_deck_transport F Ω N m t σ z]

theorem transport_eigenvector {X : Scheme} (ell : ℕ) [Fact ell.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[ell] L] {D : Type*} [CommGroup D] [Fintype D]
    (deck : D →* (Aut X)ᵐᵒᵖ) (χ : D →* Lˣ) (a : (Aut X)ᵐᵒᵖ) (τ : D →* D)
    (ha : ∀ z, deck z * a = a * deck (τ z)) (hc : (Fintype.card D : L) ≠ 0)
    (v : CoefficientH1 X ell L) (hv : v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck χ) :
    coefficientAutH1 X ell L a v ∈
      EulerPrimitiveFrobenius.characterSpace X ell L deck (χ.comp τ) := by
  apply (EulerPrimitiveFrobenius.mem_characterSpace X ell L deck _ hc _).mpr
  intro z
  have h := (EulerPrimitiveFrobenius.mem_characterSpace X ell L deck χ hc v).mp hv (τ z)
  have he : (deckH1 X ell L deck z).comp (coefficientAutH1 X ell L a) =
      (coefficientAutH1 X ell L a).comp (deckH1 X ell L deck (τ z)) := by
    change coefficientAutH1 X ell L (deck z) * coefficientAutH1 X ell L a =
      coefficientAutH1 X ell L a * coefficientAutH1 X ell L (deck (τ z))
    rw [← map_mul,← map_mul,ha z]
  have hv' := congrArg (fun u : CoefficientH1 X ell L →ₗ[L] CoefficientH1 X ell L => u v) he
  simp only [LinearMap.comp_apply,h,map_smul] at hv'
  exact hv'

theorem euler_character_transport (σ : Ω ≃ₐ[F] Ω)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N Ω)] (χ : rootsOfUnity N Ω →* Lˣ)
    (v : CoefficientH1 (branchFreeScheme N m (algebraMap F Ω t)) ell L)
    (hv : v ∈ EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m (algebraMap F Ω t))
      ell L (openDeckAut N m (algebraMap F Ω t)) χ) :
    coefficientAutH1 _ ell L (openCoefficientAut F Ω N m t σ) v ∈
      EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m (algebraMap F Ω t))
        ell L (openDeckAut N m (algebraMap F Ω t)) (χ.comp (restrictRootsOfUnity σ.symm N)) :=
  transport_eigenvector ell L _ χ _ _ (geometric_deck_transport F Ω N m t σ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) v hv

-- One primitive generator controls the sign simultaneously on every
-- root. This is the real cyclotomic base condition.
theorem real_deck_orbit [NeZero N] (σ : Ω ≃ₐ[F] Ω)
    (x : Ω) (hx : IsPrimitiveRoot x N) (a : F)
    (ha : algebraMap F Ω a = x + x⁻¹) {L : Type*} [Field L]
    (χ : rootsOfUnity N Ω →* Lˣ) :
    χ.comp (restrictRootsOfUnity σ.symm N) = χ ∨
    χ.comp (restrictRootsOfUnity σ.symm N) = χ⁻¹ := by
  have h₀ : x ≠ 0 := (hx.isUnit (NeZero.ne N)).ne_zero
  have h₁ : σ.symm x ≠ 0 := by
    intro h
    exact h₀ (σ.symm.injective (h.trans (map_zero σ.symm).symm))
  have hsum : σ.symm x + (σ.symm x)⁻¹ = x + x⁻¹ := by
    rw [← map_inv₀,← map_add,← ha,σ.symm.commutes]
  have hp : (σ.symm x - x) * (σ.symm x - x⁻¹) = 0 := by
    linear_combination (σ.symm x) * hsum + mul_inv_cancel₀ h₀ - mul_inv_cancel₀ h₁
  rcases mul_eq_zero.mp hp with h | h
  · left
    apply MonoidHom.ext
    intro z
    have hz : restrictRootsOfUnity σ.symm N z = z := by
      apply Subtype.ext
      apply Units.ext
      change σ.symm ((z : Ωˣ) : Ω) = ((z : Ωˣ) : Ω)
      obtain ⟨i,_,hi⟩ := hx.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' N (z : Ωˣ)).mp z.property)
      rw [← hi,map_pow,sub_eq_zero.mp h]
    rw [MonoidHom.comp_apply,hz]
  · right
    apply MonoidHom.ext
    intro z
    have hz : restrictRootsOfUnity σ.symm N z = z⁻¹ := by
      apply mul_eq_one_iff_eq_inv.mp
      apply Subtype.ext
      apply Units.ext
      change σ.symm ((z : Ωˣ) : Ω) * ((z : Ωˣ) : Ω) = 1
      obtain ⟨i,_,hi⟩ := hx.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' N (z : Ωˣ)).mp z.property)
      rw [← hi,map_pow,sub_eq_zero.mp h,← mul_pow,inv_mul_cancel₀ h₀,one_pow]
    change χ (restrictRootsOfUnity σ.symm N z) = (χ z)⁻¹
    rw [hz,map_inv]

open ManuscriptFields

theorem real_euler_action (n : ℕ) [NeZero n] (r : ℕ) (u : ManuscriptFields.real n)
    (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (χ : rootsOfUnity n Qbar →* Lˣ)
    (v : CoefficientH1 (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)) ell L)
    (hv : v ∈ EulerPrimitiveFrobenius.characterSpace
      (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)) ell L
      (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ) :
    coefficientAutH1 _ ell L (openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ) v ∈
      (EulerPrimitiveFrobenius.characterSpace (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u))
        ell L (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ ⊔
       EulerPrimitiveFrobenius.characterSpace (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u))
        ell L (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ⁻¹) := by
  let a : ManuscriptFields.real n := ⟨ManuscriptFields.zeta n + (ManuscriptFields.zeta n)⁻¹,
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have h := euler_character_transport (ManuscriptFields.real n) Qbar n r u σ ell L χ v hv
  rcases real_deck_orbit (ManuscriptFields.real n) Qbar n σ (ManuscriptFields.zeta n) (zeta_primitive n) a rfl χ with e | e
  · rw [e] at h
    exact Submodule.mem_sup_left h
  · rw [e] at h
    exact Submodule.mem_sup_right h

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck
open EulerOpenFrobenius EulerPrimitiveFrobenius
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

-- The inversion of the actual open Euler scheme exchanges the two deck labels.
theorem inversion_on_scheme {K : Type*} [Field K]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : K) (ht : t ≠ 0) :
    ∃ a : (Aut (branchFreeScheme N m t))ᵐᵒᵖ, a * a = 1 ∧
      ∀ z, openDeckAut N m t z * a = a * openDeckAut N m t z⁻¹ := by
  obtain ⟨_,_,f,_,hs,hd⟩ :=
    RevisedModularity.actualEulerInversionDeckAntiequivariant N m hN hm t ht
  have hsq : f.toRingHom.comp f.toRingHom = RingHom.id _ := congrArg AlgHom.toRingHom hs
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) = 𝟙 _ := by
    rw [spec_comp,hsq]
    exact Spec.map_id _
  let a : (Aut (branchFreeScheme N m t))ᵐᵒᵖ := MulOpposite.op (CategoryTheory.Aut.of
    { hom := Spec.map (CommRingCat.ofHom f.toRingHom)
      inv := Spec.map (CommRingCat.ofHom f.toRingHom)
      hom_inv_id := h
      inv_hom_id := h })
  refine ⟨a,?_,?_⟩
  · apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact h
  · intro z
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openDeck N m t z)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (openDeck N m t z⁻¹))
    rw [spec_comp,spec_comp,hd z]

-- On two disjoint summands interchanged by A, projection to the first
-- summand inverts v ↦ v + A v on the fixed space. This needs no division by two.
theorem fixed_pair_equiv_formula {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (U W : Submodule L V) (A : V →ₗ[L] V)
    (hs : ∀ v, A (A v) = v) (hu : ∀ v ∈ U, A v ∈ W) (hw : ∀ v ∈ W, A v ∈ U)
    (hd : ∀ v ∈ U, v ∈ W → v = 0) :
    ∃ e : U ≃ₗ[L] ↥((U ⊔ W) ⊓ LinearMap.ker (A - LinearMap.id)),
      ∀ x : U, (e x).val = x.val + A x.val := by
  let P := (U ⊔ W) ⊓ LinearMap.ker (A - LinearMap.id)
  let B : U →ₗ[L] V := U.subtype + A.comp U.subtype
  have hB (v : U) : B v ∈ P := by
    refine ⟨Submodule.add_mem_sup v.property (hu v v.property),?_⟩
    change A (v.val + A v.val) - (v.val + A v.val) = 0
    rw [map_add,hs,add_comm,sub_self]
  let b : U →ₗ[L] P := B.codRestrict P hB
  have hi : Function.Injective b := by
    intro x y he
    have hz : b (x-y) = 0 := by rw [map_sub,he,sub_self]
    have hv : (x-y).val + A (x-y).val = 0 := congrArg Subtype.val hz
    have hw' : (x-y).val ∈ W := by
      rw [eq_neg_iff_add_eq_zero.mpr hv]
      exact W.neg_mem (hu _ (x-y).property)
    exact sub_eq_zero.mp (Subtype.ext (hd _ (x-y).property hw'))
  have ho : Function.Surjective b := by
    intro v
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp v.property.1
    have he : A v.val - v.val = 0 := v.property.2
    rw [← hxy,map_add] at he
    have eq : A y - x = y - A x := by
      apply sub_eq_zero.mp
      calc
        _ = (A x + A y) - (x + y) := by abel
        _ = 0 := he
    have hy' : A y - x = 0 := hd _ (U.sub_mem (hw _ hy) hx)
      (by rw [eq]; exact W.sub_mem hy (hu _ hx))
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change x + A x = v.val
    have hax : A x = y := by rw [← sub_eq_zero.mp hy',hs]
    rw [hax,hxy]
  exact ⟨LinearEquiv.ofBijective b ⟨hi,ho⟩,fun _ => rfl⟩

theorem fixed_pair_equiv {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (U W : Submodule L V) (A : V →ₗ[L] V)
    (hs : ∀ v, A (A v) = v) (hu : ∀ v ∈ U, A v ∈ W) (hw : ∀ v ∈ W, A v ∈ U)
    (hd : ∀ v ∈ U, v ∈ W → v = 0) :
    Nonempty (U ≃ₗ[L] ↥((U ⊔ W) ⊓ LinearMap.ker (A - LinearMap.id))) := by
  obtain ⟨e,_⟩ := fixed_pair_equiv_formula U W A hs hu hw hd
  exact ⟨e⟩

private theorem inverse_label_twice {D L : Type*} [CommGroup D] [Field L]
    (χ : D →* Lˣ) : (χ⁻¹)⁻¹ = χ := by
  apply MonoidHom.ext
  intro z
  exact inv_inv (χ z)

private theorem scalar_eq_on_nonzero {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (a b : L) (v : V) (hn : v ≠ 0) (h : a • v = b • v) : a = b := by
  have hz : (a-b) • v = 0 := (sub_smul a b v).trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)

theorem inversion_fixed_character {X : Scheme}
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [Algebra ℚ_[ell] L]
    {D : Type*} [CommGroup D] [Fintype D] (deck : D →* (Aut X)ᵐᵒᵖ)
    (χ : D →* Lˣ) (a : (Aut X)ᵐᵒᵖ) (hs : a*a = 1)
    (ha : ∀ z, deck z * a = a * deck z⁻¹) (hc : (Fintype.card D : L) ≠ 0)
    (hne : χ ≠ χ⁻¹) :
    Nonempty (↥(EulerPrimitiveFrobenius.characterSpace X ell L deck χ) ≃ₗ[L]
      ↥((EulerPrimitiveFrobenius.characterSpace X ell L deck χ ⊔
          EulerPrimitiveFrobenius.characterSpace X ell L deck χ⁻¹) ⊓
        LinearMap.ker (coefficientAutH1 X ell L a - LinearMap.id))) := by
  let A := coefficientAutH1 X ell L a
  have swap (ψ : D →* Lˣ) (v : CoefficientH1 X ell L)
      (hv : v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck ψ) :
      A v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck ψ⁻¹ := by
    let τ : D →* D :=
      { toFun := fun z => z⁻¹
        map_one' := inv_one
        map_mul' := fun x y => by rw [mul_inv_rev,mul_comm] }
    have hτ : ψ.comp τ = ψ⁻¹ := by
      apply MonoidHom.ext
      intro z
      exact map_inv ψ z
    rw [← hτ]
    exact transport_eigenvector ell L deck ψ a τ ha hc v hv
  refine fixed_pair_equiv _ _ A ?_ (swap χ) ?_ ?_
  · intro v
    have h : A * A = 1 := by unfold A; rw [← map_mul,hs,map_one]
    exact congrArg (fun B : Module.End L (CoefficientH1 X ell L) => B v) h
  · intro v hv
    have h := swap χ⁻¹ v hv
    rw [inverse_label_twice χ] at h
    exact h
  · intro v hv hw
    by_contra hn
    apply hne
    apply MonoidHom.ext
    intro z
    apply Units.ext
    have eq := ((EulerPrimitiveFrobenius.mem_characterSpace X ell L deck χ hc v).mp hv z).symm.trans
      ((EulerPrimitiveFrobenius.mem_characterSpace X ell L deck χ⁻¹ hc v).mp hw z)
    exact scalar_eq_on_nonzero (χ z : L) ((χ⁻¹) z : L) v hn eq

theorem euler_fixed_character {K : Type*} [Field K]
    (N m : ℕ) (hN : 0 < N) (hm : m ≤ N) (t : K) (ht : t ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity N K)] (χ : rootsOfUnity N K →* Lˣ) (hne : χ ≠ χ⁻¹) :
    ∃ a : (Aut (branchFreeScheme N m t))ᵐᵒᵖ, a*a = 1 ∧
      (∀ z, openDeckAut N m t z * a = a * openDeckAut N m t z⁻¹) ∧
      Nonempty (↥(EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m t)
        ell L (openDeckAut N m t) χ) ≃ₗ[L]
        ↥((EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m t)
             ell L (openDeckAut N m t) χ ⊔
           EulerPrimitiveFrobenius.characterSpace (branchFreeScheme N m t)
             ell L (openDeckAut N m t) χ⁻¹) ⊓
          LinearMap.ker (coefficientAutH1 _ ell L a - LinearMap.id))) := by
  obtain ⟨a,hs,ha⟩ := inversion_on_scheme N m hN hm t ht
  exact ⟨a,hs,ha,inversion_fixed_character ell L _ χ a hs ha
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hne⟩

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius EulerOpenPointRealization RevisedModularity
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] (N m : ℕ) (t : F)

theorem rational_euler_inversion (hN : 0 < N) (hm : m ≤ N) (ht : t ≠ 0) :
    ∃ a : (Aut (branchFreeScheme N m (algebraMap F Ω t)))ᵐᵒᵖ, a*a = 1 ∧
      (∀ z, openDeckAut N m (algebraMap F Ω t) z * a =
        a * openDeckAut N m (algebraMap F Ω t) z⁻¹) ∧
      ∀ σ, openCoefficientAut F Ω N m t σ * a = a * openCoefficientAut F Ω N m t σ := by
  let u := algebraMap F Ω t
  obtain ⟨f,hs,hd,hcomm⟩ := actualEulerInversionGaloisEquivariant F Ω N m hN hm t ht
  have hsq : f.toRingHom.comp f.toRingHom = RingHom.id _ := congrArg AlgHom.toRingHom hs
  have h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) = 𝟙 _ := by
    rw [spec_comp,hsq]
    exact Spec.map_id _
  let a : (Aut (branchFreeScheme N m u))ᵐᵒᵖ := MulOpposite.op (CategoryTheory.Aut.of
    { hom := Spec.map (CommRingCat.ofHom f.toRingHom)
      inv := Spec.map (CommRingCat.ofHom f.toRingHom)
      hom_inv_id := h
      inv_hom_id := h })
  refine ⟨a,?_,?_,?_⟩
  · apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact h
  · intro z
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openDeck N m u z)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (openDeck N m u z⁻¹))
    rw [spec_comp,spec_comp,hd z]
  · intro σ
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ))
    rw [spec_comp,spec_comp,hcomm σ]

open ManuscriptFields

-- A stable subspace in actual geometric H¹, with dimension equal to the
-- chosen character space. Identifying the effective motive requires comparison.
theorem real_euler_stable_summand (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (χ : rootsOfUnity n Qbar →* Lˣ) (hne : χ ≠ χ⁻¹) :
    ∃ P : Submodule L (CoefficientH1
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)) ell L),
      Nonempty (↥(EulerPrimitiveFrobenius.characterSpace
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u))
        ell L (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ) ≃ₗ[L] P) ∧
      ∀ (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar) v, v ∈ P →
        coefficientAutH1 _ ell L (openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ) v ∈ P := by
  obtain ⟨a,hs,ha,hσ⟩ := rational_euler_inversion (ManuscriptFields.real n) Qbar n r u
    (NeZero.pos n) hr hu
  let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
  let deck := openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)
  let U := EulerPrimitiveFrobenius.characterSpace X ell L deck χ
  let W := EulerPrimitiveFrobenius.characterSpace X ell L deck χ⁻¹
  let A := coefficientAutH1 X ell L a
  refine ⟨(U ⊔ W) ⊓ LinearMap.ker (A - LinearMap.id),
    inversion_fixed_character ell L deck χ a hs ha (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hne,?_⟩
  intro σ v hv
  let b := openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ
  let B := coefficientAutH1 X ell L b
  have hc : B * A = A * B := by
    unfold B A b
    rw [← map_mul,← map_mul,hσ]
  constructor
  · obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hv.1
    have h₁ : B x ∈ U ⊔ W := real_euler_action n r u σ ell L χ x hx
    have h₂ : B y ∈ W ⊔ U := by
      have h := real_euler_action n r u σ ell L χ⁻¹ y hy
      rw [inverse_label_twice χ] at h
      exact h
    rw [sup_comm] at h₂
    change B v ∈ U ⊔ W
    rw [← hxy,map_add]
    exact (U ⊔ W).add_mem h₁ h₂
  · have he : A v - v = 0 := hv.2
    change A (B v) - B v = 0
    apply sub_eq_zero.mpr
    have h : A (B v) = B (A v) :=
      congrArg (fun T : Module.End L (CoefficientH1 X ell L) => T v) hc.symm
    rw [h,sub_eq_zero.mp he]

def unsplit_galois_hom :
    (Ω ≃ₐ[F] Ω) →* (Aut (branchFreeScheme N m (algebraMap F Ω t)))ᵐᵒᵖ := by
  let f := openCoefficientAut F Ω N m t
  have hm (σ τ : Ω ≃ₐ[F] Ω) : f (σ*τ) = f σ * f τ := by
    apply MulOpposite.unop_injective
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    change Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t (σ*τ))) =
      Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t σ)) ≫
        Spec.map (CommRingCat.ofHom (openCoefficientMap F Ω N m t τ))
    rw [spec_comp,open_galois_mul]
  exact { toFun := f, map_mul' := hm, map_one' := by
            have h : f 1 * f 1 = f 1 * 1 := by rw [← hm,one_mul,mul_one]
            exact mul_left_cancel h }

theorem stable_action {L V G : Type*} [Field L] [AddCommGroup V] [Module L V] [Group G]
    (ρ : Representation L G V) (P : Submodule L V)
    (h : ∀ g v, v ∈ P → ρ g v ∈ P) :
    ∃ τ : Representation L G P, ∀ g (v : P), (τ g v : V) = ρ g v.val := by
  let B (g : G) : P →ₗ[L] P :=
    ((ρ g).comp P.subtype).codRestrict P (fun v => h g v.val v.property)
  have ho : B 1 = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ 1 v.val = v.val
    rw [map_one] <;> rfl
  have hm (g k : G) : B (g*k) = B g * B k := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ (g*k) v.val = ρ g (ρ k v.val)
    rw [map_mul] <;> rfl
  exact ⟨{ toFun := B, map_one' := ho, map_mul' := hm },fun _ _ => rfl⟩

theorem real_euler_representation (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (χ : rootsOfUnity n Qbar →* Lˣ) (hne : χ ≠ χ⁻¹) :
    ∃ (P : Submodule L (CoefficientH1
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)) ell L))
      (ρ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) P),
      Nonempty (↥(EulerPrimitiveFrobenius.characterSpace
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u))
        ell L (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ) ≃ₗ[L] P) ∧
      ∀ σ (v : P), (ρ σ v).val =
        coefficientAutH1 _ ell L (openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ) v.val := by
  obtain ⟨P,he,hP⟩ := real_euler_stable_summand n r hr u hu ell L χ hne
  let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
  let ρ := (coefficientAutH1 X ell L).comp (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u)
  obtain ⟨τ,hτ⟩ := stable_action ρ P hP
  exact ⟨P,τ,he,hτ⟩

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open ManuscriptFields
set_option maxHeartbeats 3000000

-- A faithful deck label and its inverse really are distinct in the
-- manuscript range. The primitive generator has order strictly above two.
theorem faithful_label_distinct (n : ℕ) [NeZero n] (hn : 2 < n)
    {L : Type*} [Field L] (χ : rootsOfUnity n Qbar →* Lˣ)
    (hi : Function.Injective χ) : χ ≠ χ⁻¹ := by
  intro he
  let z := rootsOfUnity.mkOfPowEq (ManuscriptFields.zeta n) (zeta_primitive n).pow_eq_one
  have h : χ z = (χ z)⁻¹ := DFunLike.congr_fun he z
  have hz : z = z⁻¹ := hi (h.trans (map_inv χ z).symm)
  have hsq : z ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hz
  have hp : (ManuscriptFields.zeta n) ^ 2 = 1 := by
    change ((z : Qbarˣ) : Qbar) ^ 2 = 1
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg (fun w : rootsOfUnity n Qbar => ((w : Qbarˣ) : Qbar)) hsq
  exact (Nat.not_le.mpr hn) (Nat.le_of_dvd (by decide : 0 < 2)
    ((zeta_primitive n).dvd_of_pow_eq_one 2 hp))

end PaperIII.Effective21

namespace PaperIII.Effective21
open ManuscriptFields ActualEulerGeneralDeck EulerOpenFrobenius EulerPrimitiveFrobenius
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem cyclotomic_euler_representation (n : ℕ) [NeZero n] (hn : 2 < n) (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (ι : ManuscriptFields.full n →+* L) :
    ∃ χ : rootsOfUnity n Qbar →* Lˣ, Function.Injective χ ∧
    (∀ (z : rootsOfUnity n Qbar) (w : ManuscriptFields.full n),
      algebraMap (ManuscriptFields.full n) Qbar w = ((z : Qbarˣ) : Qbar) → (χ z : L) = ι w) ∧
    ∃ (P : Submodule L (CoefficientH1
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)) ell L))
      (ρ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) P),
      Nonempty (↥(EulerPrimitiveFrobenius.characterSpace
        (branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u))
        ell L (openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)) χ) ≃ₗ[L] P) ∧
      ∀ σ (v : P), (ρ σ v).val =
        coefficientAutH1 _ ell L (openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ) v.val := by
  obtain ⟨χ,hi,hval⟩ := faithful_deck_character Qbar (root_primitive n) ι
  exact ⟨χ,hi,hval,real_euler_representation n r hr u hu ell L χ
    (faithful_label_distinct n hn χ hi)⟩

end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius ManuscriptFields
noncomputable section
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Descend the action directly to the first summand. Restriction to
elements preserving that summand recovers the original action. -/
theorem descend_swapped_action {L V G : Type*} [Field L] [AddCommGroup V]
    [Module L V] [Group G] (ρ : Representation L G V)
    (U W : Submodule L V) (A : Module.End L V)
    (hs : ∀ x, A (A x) = x) (ha : ∀ x ∈ U, A x ∈ W) (hb : ∀ x ∈ W, A x ∈ U)
    (hd : ∀ x ∈ U, x ∈ W → x = 0)
    (hc : ∀ g x, ρ g (A x) = A (ρ g x))
    (ho : ∀ g x, x ∈ U → ρ g x ∈ U ∨ ρ g x ∈ W) :
    ∃ τ : Representation L G U, ∀ g (x : U),
      (ρ g x.val ∈ U → (τ g x).val = ρ g x.val) ∧
      (ρ g x.val ∈ W → (τ g x).val = A (ρ g x.val)) ∧
      (τ g x).val + A (τ g x).val = ρ g (x.val + A x.val) := by
  let B : U →ₗ[L] V := U.subtype + A.comp U.subtype
  have inj : Function.Injective B := by
    intro x y e
    have h : B (x-y) = 0 := by rw [map_sub,e,sub_self]
    have z : (x-y).val + A (x-y).val = 0 := h
    have hw : (x-y).val ∈ W := by
      rw [eq_neg_iff_add_eq_zero.mpr z]
      exact W.neg_mem (ha _ (x-y).property)
    exact sub_eq_zero.mp (Subtype.ext (hd _ (x-y).property hw))
  have hrel (g : G) (x : U) : ρ g (B x) = ρ g x.val + A (ρ g x.val) := by
    change ρ g (x.val + A x.val) = _
    rw [map_add,hc]
  have hpre (g : G) (x : U) : ∃ y : U, B y = ρ g (B x) := by
    rw [hrel]
    rcases ho g x x.property with h | h
    · exact ⟨⟨_,h⟩,rfl⟩
    · refine ⟨⟨_,hb _ h⟩,?_⟩
      change A (ρ g x.val) + A (A (ρ g x.val)) = _
      rw [hs,add_comm]
  choose T hT using hpre
  let b (g : G) : Module.End L U :=
    { toFun := T g
      map_add' := fun x y => inj (by rw [hT,map_add,map_add,map_add,hT,hT])
      map_smul' := fun c x => inj (by
        change B (T g (c • x)) = B (c • T g x)
        rw [hT,map_smul,map_smul,map_smul,hT]) }
  have hb' (g : G) (x : U) : B (b g x) = ρ g (B x) := hT g x
  let τ : Representation L G U :=
    { toFun := b
      map_one' := by
        apply LinearMap.ext
        intro x
        apply inj
        rw [hb',map_one]
        rfl
      map_mul' := by
        intro g k
        apply LinearMap.ext
        intro x
        apply inj
        change B (b (g*k) x) = B (b g (b k x))
        rw [hb',map_mul,hb',hb']
        rfl }
  refine ⟨τ,fun g x => ⟨?_,?_,hb' g x⟩⟩
  · intro h
    have e : b g x = ⟨_,h⟩ := inj ((hb' g x).trans (hrel g x))
    exact congrArg Subtype.val e
  · intro h
    have e : b g x = ⟨_,hb _ h⟩ := by
      apply inj
      rw [hb',hrel]
      change _ = A (ρ g x.val) + A (A (ρ g x.val))
      rw [hs,add_comm]
    exact congrArg Subtype.val e

/-- The actual action over the real field on the single character space.
The two formulas also identify the restriction to the subgroup fixing
the deck roots, and the action on the other coset. -/
theorem real_character_equivariant_descent (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (χ : rootsOfUnity n Qbar →* Lˣ) (hne : χ ≠ χ⁻¹) :
    let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let deck := openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let U := EulerPrimitiveFrobenius.characterSpace X ell L deck χ
    let ρ := (coefficientAutH1 X ell L).comp
      (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u)
    ∃ (a : (Aut X)ᵐᵒᵖ) (τ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) U),
      a*a = 1 ∧ (∀ z, deck z * a = a * deck z⁻¹) ∧
      (∀ σ (x : U),
        (χ.comp (restrictRootsOfUnity σ.symm n) = χ → (τ σ x).val = ρ σ x.val) ∧
        (χ.comp (restrictRootsOfUnity σ.symm n) = χ⁻¹ → (τ σ x).val =
          coefficientAutH1 X ell L a (ρ σ x.val))) ∧
      let W := EulerPrimitiveFrobenius.characterSpace X ell L deck χ⁻¹
      let A := coefficientAutH1 X ell L a
      ∃ e : U ≃ₗ[L] ↥((U ⊔ W) ⊓ LinearMap.ker (A - LinearMap.id)),
        (∀ x : U, (e x).val = x.val + A x.val) ∧
        ∀ σ (x : U), (e (τ σ x)).val = ρ σ (e x).val := by
  intro X deck U ρ
  let W := EulerPrimitiveFrobenius.characterSpace X ell L deck χ⁻¹
  obtain ⟨a,hs,ha,hσ⟩ := rational_euler_inversion (ManuscriptFields.real n) Qbar n r u
    (NeZero.pos n) hr hu
  let A := coefficientAutH1 X ell L a
  have hc : (Fintype.card (rootsOfUnity n Qbar) : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have swap (ψ : rootsOfUnity n Qbar →* Lˣ) (v : CoefficientH1 X ell L)
      (hv : v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck ψ) :
      A v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck ψ⁻¹ := by
    let ι : rootsOfUnity n Qbar →* rootsOfUnity n Qbar :=
      { toFun := fun z => z⁻¹
        map_one' := inv_one
        map_mul' := fun x y => by rw [mul_inv_rev,mul_comm] }
    have hi : ψ.comp ι = ψ⁻¹ := MonoidHom.ext (fun z => map_inv ψ z)
    rw [← hi]
    exact transport_eigenvector ell L deck ψ a ι ha hc v hv
  have hA (v) : A (A v) = v := by
    have h : A * A = 1 := by unfold A; rw [← map_mul,hs,map_one]
    exact congrArg (fun B : Module.End L (CoefficientH1 X ell L) => B v) h
  have hw (v) (hv : v ∈ W) : A v ∈ U := by
    have h := swap χ⁻¹ v hv
    rw [inverse_label_twice χ] at h
    exact h
  have hd (v) (hv : v ∈ U) (hw' : v ∈ W) : v = 0 := by
    by_contra hn
    apply hne
    apply MonoidHom.ext
    intro z
    apply Units.ext
    have eq := ((EulerPrimitiveFrobenius.mem_characterSpace X ell L deck χ hc v).mp hv z).symm.trans
      ((EulerPrimitiveFrobenius.mem_characterSpace X ell L deck χ⁻¹ hc v).mp hw' z)
    exact scalar_eq_on_nonzero (χ z : L) ((χ⁻¹) z : L) v hn eq
  have comm (σ) (v) : ρ σ (A v) = A (ρ σ v) := by
    let b := openCoefficientAut (ManuscriptFields.real n) Qbar n r u σ
    let B := coefficientAutH1 X ell L b
    have h : B * A = A * B := by unfold B A b; rw [← map_mul,← map_mul,hσ]
    exact congrArg (fun T : Module.End L (CoefficientH1 X ell L) => T v) h
  have move (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar) (v) (hv : v ∈ U) :
      ρ σ v ∈ EulerPrimitiveFrobenius.characterSpace X ell L deck
        (χ.comp (restrictRootsOfUnity σ.symm n)) :=
    euler_character_transport (ManuscriptFields.real n) Qbar n r u σ ell L χ v hv
  have orbit (σ) (v) (hv : v ∈ U) : ρ σ v ∈ U ∨ ρ σ v ∈ W := by
    let c : ManuscriptFields.real n := ⟨ManuscriptFields.zeta n + (ManuscriptFields.zeta n)⁻¹,
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have h := move σ v hv
    rcases real_deck_orbit (ManuscriptFields.real n) Qbar n σ (ManuscriptFields.zeta n)
        (zeta_primitive n) c rfl χ with e | e
    · rw [e] at h
      exact Or.inl h
    · rw [e] at h
      exact Or.inr h
  obtain ⟨τ,hτ⟩ := descend_swapped_action ρ U W A hA (swap χ) hw hd comm orbit
  obtain ⟨e,he⟩ := fixed_pair_equiv_formula U W A hA (swap χ) hw hd
  refine ⟨a,τ,hs,ha,?_,e,he,?_⟩
  · intro σ x
    have h := move σ x.val x.property
    constructor
    · intro eq
      rw [eq] at h
      exact (hτ σ x).1 h
    · intro eq
      rw [eq] at h
      exact (hτ σ x).2.1 h
  intro σ x
  rw [he,he]
  exact (hτ σ x).2.2

theorem real_character_descent (n : ℕ) [NeZero n] (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (χ : rootsOfUnity n Qbar →* Lˣ) (hne : χ ≠ χ⁻¹) :
    let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let deck := openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let U := EulerPrimitiveFrobenius.characterSpace X ell L deck χ
    let ρ := (coefficientAutH1 X ell L).comp
      (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u)
    ∃ (a : (Aut X)ᵐᵒᵖ) (τ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) U),
      a*a = 1 ∧ (∀ z, deck z * a = a * deck z⁻¹) ∧
      ∀ σ (x : U),
        (χ.comp (restrictRootsOfUnity σ.symm n) = χ → (τ σ x).val = ρ σ x.val) ∧
        (χ.comp (restrictRootsOfUnity σ.symm n) = χ⁻¹ → (τ σ x).val =
          coefficientAutH1 X ell L a (ρ σ x.val)) := by
  obtain ⟨a,τ,hs,ha,hτ,_⟩ := real_character_equivariant_descent n r hr u hu ell L χ hne
  exact ⟨a,τ,hs,ha,hτ⟩

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius ManuscriptFields
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The two descent cases are detected by one cyclotomic generator,
independently of the choice of faithful coefficient embedding. -/
theorem deck_label_fixed_iff (n : ℕ) [NeZero n] {L : Type*} [Field L]
    (χ : rootsOfUnity n Qbar →* Lˣ) (hi : Function.Injective χ)
    (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar) :
    χ.comp (restrictRootsOfUnity σ.symm n) = χ ↔
    σ (ManuscriptFields.zeta n) = ManuscriptFields.zeta n := by
  constructor
  · intro h
    let z := rootsOfUnity.mkOfPowEq (ManuscriptFields.zeta n) (zeta_primitive n).pow_eq_one
    have e : restrictRootsOfUnity σ.symm n z = z := hi (DFunLike.congr_fun h z)
    have hz : σ.symm (ManuscriptFields.zeta n) = ManuscriptFields.zeta n :=
      congrArg (fun w : rootsOfUnity n Qbar => ((w : Qbarˣ) : Qbar)) e
    exact (congrArg σ hz).symm.trans (σ.apply_symm_apply _)
  · intro h
    have hz : σ.symm (ManuscriptFields.zeta n) = ManuscriptFields.zeta n :=
      (congrArg σ.symm h).symm.trans (σ.symm_apply_apply _)
    apply MonoidHom.ext
    intro z
    have e : restrictRootsOfUnity σ.symm n z = z := by
      apply Subtype.ext
      apply Units.ext
      change σ.symm ((z : Qbarˣ) : Qbar) = ((z : Qbarˣ) : Qbar)
      obtain ⟨i,_,hpow⟩ := (zeta_primitive n).eq_pow_of_pow_eq_one
        ((mem_rootsOfUnity' n (z : Qbarˣ)).mp z.property)
      rw [← hpow,map_pow,hz]
    rw [MonoidHom.comp_apply,e]

/-- On the stabilizer of ζ the real descent acts by coefficient
transport alone. On its complement transport is followed by geometric
inversion. The representation is on the original χ-space itself. -/
theorem cyclotomic_character_descent (n : ℕ) [NeZero n] (hn : 2 < n) (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (ι : ManuscriptFields.full n →+* L) :
    ∃ χ : rootsOfUnity n Qbar →* Lˣ, Function.Injective χ ∧
    (∀ (z : rootsOfUnity n Qbar) (w : ManuscriptFields.full n),
      algebraMap (ManuscriptFields.full n) Qbar w = ((z : Qbarˣ) : Qbar) → (χ z : L) = ι w) ∧
    let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let deck := openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let U := EulerPrimitiveFrobenius.characterSpace X ell L deck χ
    let ρ := (coefficientAutH1 X ell L).comp
      (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u)
    ∃ (a : (Aut X)ᵐᵒᵖ) (τ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) U),
      a*a = 1 ∧ (∀ z, deck z * a = a * deck z⁻¹) ∧
      ∀ (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar) (x : U),
        (σ (ManuscriptFields.zeta n) = ManuscriptFields.zeta n →
          (τ σ x).val = ρ σ x.val) ∧
        (σ (ManuscriptFields.zeta n) ≠ ManuscriptFields.zeta n →
          (τ σ x).val = coefficientAutH1 X ell L a (ρ σ x.val)) := by
  obtain ⟨χ,hi,hval⟩ := faithful_deck_character Qbar (root_primitive n) ι
  obtain ⟨a,τ,hs,ha,hτ⟩ := real_character_descent n r hr u hu ell L χ
    (faithful_label_distinct n hn χ hi)
  refine ⟨χ,hi,hval,a,τ,hs,ha,?_⟩
  intro σ x
  have h := deck_label_fixed_iff n χ hi σ
  refine ⟨fun e => (hτ σ x).1 (h.mpr e),?_⟩
  intro e
  let c : ManuscriptFields.real n := ⟨ManuscriptFields.zeta n + (ManuscriptFields.zeta n)⁻¹,
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  exact (hτ σ x).2 ((real_deck_orbit (ManuscriptFields.real n) Qbar n σ
    (ManuscriptFields.zeta n) (zeta_primitive n) c rfl χ).resolve_left (fun w => e (h.mp w)))

end
end PaperIII.Effective21

namespace PaperIII.Effective21
open AlgebraicGeometry CategoryTheory ActualEulerGeneralDeck EulerArithmeticFrobeniusRoot
open EulerOpenFrobenius EulerPrimitiveFrobenius ManuscriptFields Topology Filter
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Testing continuity on the original summand at the identity suffices.
Right translation moves the test point, so there is no need to assume
continuity of a chosen inversion operator on the ambient space. -/
theorem descent_orbit_continuity {K Ω L V : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] [Field L] [AddCommGroup V] [Module L V] [TopologicalSpace V]
    (z : Ω) (U : Submodule L V) (ρ : Representation L (Ω ≃ₐ[K] Ω) V)
    (τ : Representation L (Ω ≃ₐ[K] Ω) U)
    (h : ∀ (σ : Ω ≃ₐ[K] Ω) (x : U), σ z = z → (τ σ x).val = ρ σ x.val) :
    (∀ x : U, ContinuousAt (fun σ => ρ σ x.val) 1) ↔
    (∀ x : U, Continuous (fun σ => (τ σ x).val)) := by
  have ho := stabilizer_isOpen_of_isIntegral (K := K) z
  have he (x : U) : (fun σ => (τ σ x).val) =ᶠ[𝓝 1] (fun σ => ρ σ x.val) := by
    filter_upwards [ho.mem_nhds (MulAction.stabilizer (Ω ≃ₐ[K] Ω) z).one_mem] with σ hσ
    exact h σ x hσ
  constructor
  · intro ha x
    apply continuous_iff_continuousAt.mpr
    intro g
    have ht : ContinuousAt (fun σ => (τ σ (τ g x)).val) 1 :=
      (ha (τ g x)).congr (he (τ g x)).symm
    have hm : ContinuousAt (fun σ => σ * g⁻¹) g := continuousAt_id.mul continuousAt_const
    have hb : ContinuousAt (fun σ => (τ σ (τ g x)).val) (g * g⁻¹) := by
      rw [mul_inv_cancel]
      exact ht
    have hc : ContinuousAt (fun σ => (τ (σ * g⁻¹) (τ g x)).val) g :=
      hb.comp (f := fun σ => σ * g⁻¹) (x := g) hm
    have heq : (fun σ => (τ (σ * g⁻¹) (τ g x)).val) = (fun σ => (τ σ x).val) := by
      funext σ
      change ((τ (σ * g⁻¹) * τ g) x).val = _
      rw [← map_mul,mul_assoc,inv_mul_cancel,mul_one]
    rw [heq] at hc
    exact hc
  · intro ht x
    exact (ht x).continuousAt.congr (he x)

/-- Exact continuity criterion for the descended Euler character space
over the real cyclotomic field, for any chosen coefficient topology. -/
theorem cyclotomic_continuity_criterion (n : ℕ) [NeZero n] (hn : 2 < n) (r : ℕ) (hr : r ≤ n)
    (u : ManuscriptFields.real n) (hu : u ≠ 0)
    (ell : ℕ) [Fact ell.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ_[ell] L]
    [Fintype (rootsOfUnity n Qbar)] (ι : ManuscriptFields.full n →+* L) :
    ∃ χ : rootsOfUnity n Qbar →* Lˣ, Function.Injective χ ∧
    (∀ (z : rootsOfUnity n Qbar) (w : ManuscriptFields.full n),
      algebraMap (ManuscriptFields.full n) Qbar w = ((z : Qbarˣ) : Qbar) → (χ z : L) = ι w) ∧
    let X := branchFreeScheme n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let deck := openDeckAut n r (algebraMap (ManuscriptFields.real n) Qbar u)
    let U := EulerPrimitiveFrobenius.characterSpace X ell L deck χ
    let ρ := (coefficientAutH1 X ell L).comp
      (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u)
    ∃ (a : (Aut X)ᵐᵒᵖ) (τ : Representation L (Qbar ≃ₐ[ManuscriptFields.real n] Qbar) U),
      a*a = 1 ∧ (∀ z, deck z * a = a * deck z⁻¹) ∧
      (∀ (σ : Qbar ≃ₐ[ManuscriptFields.real n] Qbar) (x : U),
        (σ (ManuscriptFields.zeta n) = ManuscriptFields.zeta n →
          (τ σ x).val = ρ σ x.val) ∧
        (σ (ManuscriptFields.zeta n) ≠ ManuscriptFields.zeta n →
          (τ σ x).val = coefficientAutH1 X ell L a (ρ σ x.val))) ∧
      ∀ [_t : TopologicalSpace (CoefficientH1 X ell L)],
        ((∀ x : U, ContinuousAt (fun σ => ρ σ x.val) 1) ↔
          ∀ x : U, Continuous (fun σ => (τ σ x).val)) := by
  obtain ⟨χ,hi,hval,a,τ,hs,ha,hτ⟩ := cyclotomic_character_descent n hn r hr u hu ell L ι
  refine ⟨χ,hi,hval,a,τ,hs,ha,hτ,?_⟩
  intro t
  exact descent_orbit_continuity (K := ManuscriptFields.real n) (ManuscriptFields.zeta n)
    _ ((coefficientAutH1 _ ell L).comp (unsplit_galois_hom (ManuscriptFields.real n) Qbar n r u))
    τ (fun σ x => (hτ σ x).1)

end
end PaperIII.Effective21
