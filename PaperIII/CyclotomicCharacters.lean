import PaperIII.ActualEuler

/-! Campaign C: good-prime reduction of cyclotomic roots and construction
of actual multiplicative characters.
The reduction proof follows the supplied AxiomProver archive,
HilbertModularity/NumberTheory/CyclotomicResidue.lean, using Mathlib's
cyclotomic polynomial identities. No admitted literature input is imported. -/
namespace PaperIII
open Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
noncomputable section

theorem primitive_root_good_reduction {R S : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]
    {N : ℕ} [NeZero N] [NeZero (N : S)] {z : R} (hz : IsPrimitiveRoot z N)
    (f : R →+* S) : IsPrimitiveRoot (f z) N := by
  apply isRoot_cyclotomic_iff.mp
  have h := isRoot_cyclotomic_iff.mpr hz
  change (cyclotomic N S).eval (f z) = 0
  rw [← map_cyclotomic N f, eval_map_apply, h, map_zero]

theorem primitive_root_reduction_injective {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S]
    {N : ℕ} [NeZero N] {z x y : R} (hz : IsPrimitiveRoot z N)
    (f : R →+* S) (hfz : IsPrimitiveRoot (f z) N)
    (hx : x^N = 1) (hy : y^N = 1) (hxy : f x = f y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hy
  have hij := hfz.pow_inj hi hj (by simpa only [map_pow] using hxy)
  rw [hij]

/-- An actual algebraic-integer primitive root in a cyclotomic number field. -/
def chosenCyclotomicInteger (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K] : 𝓞 K :=
  ⟨IsCyclotomicExtension.zeta N ℚ K,
    (IsCyclotomicExtension.zeta_spec N ℚ K).isIntegral (NeZero.pos N)⟩

theorem chosenCyclotomicInteger_primitive (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K] :
    IsPrimitiveRoot (chosenCyclotomicInteger N K) N :=
  (IsCyclotomicExtension.zeta_spec N ℚ K).of_map_of_injective
    (f := algebraMap (𝓞 K) K) NumberField.RingOfIntegers.coe_injective

theorem chosenCyclotomicInteger_residue_primitive (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (N : 𝓞 K) ∉ P) :
    IsPrimitiveRoot (Ideal.Quotient.mk P (chosenCyclotomicInteger N K)) N := by
  have : NeZero (N : 𝓞 K ⧸ P) := ⟨by
    intro h
    apply hP
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_natCast] using h⟩
  exact primitive_root_good_reduction (chosenCyclotomicInteger_primitive N K)
    (Ideal.Quotient.mk P)

theorem cyclotomic_character_exists (N : ℕ) [NeZero N]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    (F : Type*) [Field F] [Fintype F] (hN : N ∣ Fintype.card F - 1) :
    ∃ chi : MulChar F (𝓞 K), orderOf chi = N :=
  MulChar.exists_mulChar_orderOf F hN (chosenCyclotomicInteger_primitive N K)

/-- Compatible complete-block target has exact order d. -/
theorem compatible_target_order {F R : Type*} [Field F] [CommRing R]
    (chi : MulChar F R) (L d : ℕ) (hL : L ≠ 0)
    (hchi : orderOf chi = L*d) : orderOf (chi^L) = d := by
  rw [orderOf_pow_of_dvd hL (by rw [hchi]; exact dvd_mul_right L d), hchi]
  exact Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hL)

/-- The m-th power has exact order N when m is primitive. -/
theorem primitive_character_power_order {F R : Type*} [Field F] [CommRing R]
    (chi : MulChar F R) (N m : ℕ) (hchi : orderOf chi = N) (hm : m.Coprime N) :
    orderOf (chi^m) = N := by
  have hc : (orderOf chi).Coprime m := by rw [hchi]; exact hm.symm
  rw [hc.orderOf_pow, hchi]

end
end PaperIII
