import PaperIII.EulerFourier

/-! Campaign A: genuine finite-field character orthogonality.
We use Mathlib's duality of finite abelian groups and the cardinality
of the full character group (not an assumed Fourier identity). -/
namespace PaperIII
noncomputable section
variable {F K : Type*} [Field F] [Fintype F] [Field K]
  [HasEnoughRootsOfUnity K (Monoid.exponent Fˣ)]
  [Fintype (MulChar F K)]

theorem full_character_card :
    Fintype.card (MulChar F K) = Fintype.card F - 1 := by
  classical
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, Fintype.card_units]

/-- Evaluation on a nonidentity unit is a nontrivial character of the dual
group, hence its full sum vanishes. -/
theorem character_sum_at_unit_ne_one (u : Fˣ) (hu : (u : F) ≠ 1) :
    (∑ phi : MulChar F K, phi u) = 0 := by
  let eta := (MulChar.mulCharEquiv F K).symm u
  have he : eta ≠ 1 := by
    obtain ⟨chi,hchi⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F K hu
    intro h
    apply hchi
    have heval : eta chi = chi u := MulChar.mulCharEquiv_symm_apply_apply u chi
    rw [h, MulChar.one_apply (Group.isUnit chi)] at heval
    exact heval.symm
  have hs := MulChar.sum_eq_zero_of_ne_one he
  simpa only [eta, MulChar.mulCharEquiv_symm_apply_apply] using hs

theorem full_character_orthogonality [DecidableEq F] (t : F) (ht : t ≠ 0) (u : F) :
    (∑ phi : MulChar F K, phi⁻¹ u * phi t) =
      if u = t then (Fintype.card F : K)-1 else 0 := by
  classical
  by_cases hu : u = 0
  · subst u
    simp [MulChar.map_zero, ht.symm]
  · by_cases h : u = t
    · subst u
      have he : ∀ phi : MulChar F K, phi⁻¹ t * phi t = 1 := by
        intro phi
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, if_true]
      rw [full_character_card (F := F) (K := K),
        Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
    · let v : Fˣ := Units.mk0 (u⁻¹*t) (mul_ne_zero (inv_ne_zero hu) ht)
      have hv : (v : F) ≠ 1 := by
        intro H
        apply h
        change u⁻¹*t = 1 at H
        have H' := congrArg (fun z : F => u*z) H
        simpa [← mul_assoc, hu] using H'.symm
      rw [if_neg h, ← character_sum_at_unit_ne_one (K := K) v hv]
      apply Finset.sum_congr rfl
      intro phi _
      rw [MulChar.inv_apply', ← map_mul]
      rfl

/-- Full inversion, with orthogonality proved from the splitting-field
condition rather than passed as a character-sum hypothesis. -/
theorem actualEulerFourier_full_inversion [DecidableEq F] [CharZero K]
    (A : MulChar F K) (t : F) (ht : t ≠ 0) :
    actualEulerS A t =
      (∑ phi : MulChar F K,
        jacobiSum (A*phi) A⁻¹ * jacobiSum phi⁻¹ A * phi t) /
          ((Fintype.card F : K)-1) :=
  actualEulerFourier_inversion A t ht (full_character_orthogonality t ht)

/-- A character of maximal order enumerates every member of the character
group by its first q-1 nonnegative powers, as in the manuscript. -/
theorem generator_character_image [DecidableEq (MulChar F K)] (omega : MulChar F K)
    (hw : orderOf omega = Fintype.card F - 1) :
    (Finset.range (Fintype.card F - 1)).image (fun j => omega^j) = Finset.univ := by
  classical
  have hi : Set.InjOn (fun j : ℕ => omega^j)
      (Finset.range (Fintype.card F - 1) : Set ℕ) := by
    rw [Finset.coe_range, ← hw]
    exact pow_injOn_Iio_orderOf
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn hi, Finset.card_range, full_character_card (F := F) (K := K)]

end
end PaperIII
