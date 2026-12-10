import PaperIII.ActualCyclotomicKernel
import PaperIII.Manuscript29EdgeCertificate

/-! The actual lowering-edge field equality in the same algebraic
closure, not just an abstract degree-two extension. -/
namespace PaperIII.ActualEdgeFieldEquality
open ManuscriptFields ActualQuadraticRestriction Manuscript29EdgeCertificate IntermediateField
noncomputable section
variable (N ell : ℕ) [NeZero N] [NeZero ell]

theorem edgeField_le (hd : ell ∣ N) :
    cyclotomicEdgeField N ell ≤ quadraticField N := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x rfl
  exact primitive_divisor_mem ell N hd

theorem zeta_not_real (hd : ell ∣ N) (hell : 2 < ell) :
    zeta ell ∉ real N := by
  intro hr
  let w : full N := ⟨zeta ell,primitive_divisor_mem ell N hd⟩
  have hw : IsPrimitiveRoot w ell := by
    refine ⟨?_,?_⟩
    · apply (full N).val.injective
      rw [map_pow,map_one]
      change (zeta ell)^ell = 1
      exact (zeta_primitive ell).pow_eq_one
    · intro l hl
      apply (zeta_primitive ell).dvd_of_pow_eq_one l
      have hh := congrArg (full N).val hl
      rw [map_pow,map_one] at hh
      change (zeta ell)^l = 1 at hh
      exact hh
  have hfix : conjugation N w = w :=
    (conjugation_fixed_iff N w).mpr hr
  have hinv := conjugation_primitive N ell w hw hd
  exact NearTermFields.primitive_not_fixed_by_inversion hell hw (hfix.symm.trans hinv)

theorem actual_edge_field_eq (hd : ell ∣ N) (hell : 2 < ell) :
    cyclotomicEdgeField N ell = quadraticField N := by
  have hN : 2 < N := lt_of_lt_of_le hell (Nat.le_of_dvd (NeZero.pos N) hd)
  have hle := edgeField_le N ell hd
  have hnot : cyclotomicEdgeField N ell ≠ ⊥ := by
    intro h
    have hm : zeta ell ∈ cyclotomicEdgeField N ell :=
      IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    rw [h] at hm
    obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hm
    apply zeta_not_real N ell hd hell
    rw [← hx]
    exact x.property
  letI : FiniteDimensional (real N) (cyclotomicEdgeField N ell) :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := real N) (zeta ell))
  apply IntermediateField.eq_of_le_of_finrank_le hle
  rw [quadraticField_degree N hN]
  have hp : 0 < Module.finrank (real N) (cyclotomicEdgeField N ell) :=
    Module.finrank_pos
  have hn : Module.finrank (real N) (cyclotomicEdgeField N ell) ≠ 1 :=
    fun h => hnot (IntermediateField.finrank_eq_one_iff.mp h)
  omega

theorem edge_subgroup_is_quadratic_kernel (hd : ell ∣ N) (hell : 2 < ell) :
    edgeGaloisSubgroup N ell = (quadraticQuotient N).ker := by
  rw [quadraticQuotient_kernel]
  change (cyclotomicEdgeField N ell).fixingSubgroup = (quadraticField N).fixingSubgroup
  rw [actual_edge_field_eq N ell hd hell]

end
end PaperIII.ActualEdgeFieldEquality
