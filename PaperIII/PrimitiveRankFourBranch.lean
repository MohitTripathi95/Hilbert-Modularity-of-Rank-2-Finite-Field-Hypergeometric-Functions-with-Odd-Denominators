import PaperIII.PrimitiveRankTrace

/-! Character average for a four-branch tame cyclic cover. The geometric
trace hypotheses are explicit: no smooth proper curve or Lefschetz
fixed-point formula is supplied by this algebraic result. -/
namespace PaperIII.PrimitiveRankFourBranch
noncomputable section
variable {L G : Type*} [Field L] [CommGroup G] [Fintype G]

theorem inverse_character_sum_zero (chi : G →* Lˣ)
    (hchi : ∃ h : G, chi h ≠ 1) :
    (∑ g : G, ((chi g : L)⁻¹)) = 0 := by
  classical
  obtain ⟨h,hh⟩ := hchi
  have hc : (chi h : L)⁻¹ ≠ 1 := by
    intro he
    apply hh
    apply Units.ext
    have he' := congrArg Inv.inv he
    simpa using he'
  have hsum : (chi h : L)⁻¹ * (∑ g : G, (chi g : L)⁻¹) =
      ∑ g : G, (chi g : L)⁻¹ := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    simp [map_mul,mul_inv_rev,mul_comm]
  have hz : ((chi h : L)⁻¹-1) * (∑ g : G, (chi g : L)⁻¹) = 0 := by
    rw [sub_mul,hsum,one_mul,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

variable {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

theorem rank_from_four_branch_traces [CharZero L] [DecidableEq G]
    (chi : G →* Lˣ) (rho : Representation L G V)
    (hchi : ∃ h : G, chi h ≠ 1)
    (hcard : (Fintype.card G : L) ≠ 0)
    (htrace : ∀ g : G, LinearMap.trace L V (rho g) =
      if g = 1 then 2*(Fintype.card G : L)-2 else -2) :
    Module.finrank L (ArchivePrimitiveProjectors.characterProjector chi rho).range = 2 := by
  classical
  apply PrimitiveRankTrace.character_projector_rank_two chi rho hcard
  have he : ∀ g : G, ((chi g : L)⁻¹) * LinearMap.trace L V (rho g) =
      (-2 : L) * (chi g : L)⁻¹ +
        (if g = 1 then 2*(Fintype.card G : L) else 0) := by
    intro g
    rw [htrace]
    by_cases hg : g = 1
    · subst g
      simp
      <;> ring
    · simp [hg]
      <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    inverse_character_sum_zero chi hchi, mul_zero, zero_add]
  simp [hcard, mul_comm, mul_left_comm, mul_assoc]

end
end PaperIII.PrimitiveRankFourBranch
