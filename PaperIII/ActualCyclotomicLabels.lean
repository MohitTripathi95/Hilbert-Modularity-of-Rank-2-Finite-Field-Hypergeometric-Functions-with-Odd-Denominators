import PaperIII.ActualAdmissibleNormalization
import PaperIII.ManuscriptFields
/-! Construct actual label embeddings from the cyclotomic automorphisms
and establish equality of the full fields at N and 2N for odd N. -/
namespace PaperIII.ActualCyclotomicLabels
open ManuscriptFields IntermediateField Matrix LemmaMonodromy
noncomputable section

theorem rootEquiv_apply_root (N : ℕ) [NeZero N] (w : full N) (hw : IsPrimitiveRoot w N) :
    rootEquiv N w hw (root N) = w := by
  have h : minpoly ℚ ((root_primitive N).powerBasis ℚ).gen =
      minpoly ℚ (hw.powerBasis ℚ).gen := by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    exact ((root_primitive N).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm.trans
      (hw.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)))
  simpa only [rootEquiv,IsPrimitiveRoot.powerBasis_gen] using
    PowerBasis.equivOfMinpoly_gen ((root_primitive N).powerBasis ℚ) (hw.powerBasis ℚ) h

def labelledEmbedding (N m : ℕ) [NeZero N] (hm : m.Coprime N) : real N →ₐ[ℚ] full N :=
  (rootEquiv N ((root N)^m) ((root_primitive N).pow_of_coprime m hm)).toAlgHom.comp
    (IntermediateField.inclusion (real_le_full N))

def tau (N : ℕ) [NeZero N] : real N :=
  ⟨zeta N + (zeta N)⁻¹,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

theorem labelled_tau (N m : ℕ) [NeZero N] (hm : m.Coprime N) :
    labelledEmbedding N m hm (tau N) = (root N)^m + (root N)⁻¹^m := by
  change rootEquiv N ((root N)^m) ((root_primitive N).pow_of_coprime m hm)
    (root N + (root N)⁻¹) = _
  rw [map_add,map_inv₀,rootEquiv_apply_root,inv_pow]

theorem labelled_actual_triple (N m : ℕ) [NeZero N] (hm : m.Coprime N) :
    let f := (labelledEmbedding N m hm).toRingHom
    (U0 : Matrix (Fin 2) (Fin 2) (real N)).map f = U0 ∧
    (U1 (tau N)).map f = U1 ((root N)^m+(root N)⁻¹^m) ∧
    (Uinf (tau N)).map f = Uinf ((root N)^m+(root N)⁻¹^m) := by
  dsimp
  exact PriorityAdmissible.labelled_triple_comparison _ _ _ (labelled_tau N m hm)

theorem odd_full_field_eq (N : ℕ) [NeZero N] [NeZero (2*N)] (ho : Odd N) :
    full (2*N) = full N := by
  have hN : 0 < N := NeZero.pos N
  have hw := zeta_primitive (2*N)
  have hsq : (zeta (2*N))^2 ∈ full N := by
    have he : ((zeta (2*N))^2)^N = 1 := by rw [← pow_mul]; exact hw.pow_eq_one
    obtain ⟨m,_,hm⟩ := (zeta_primitive N).eq_pow_of_pow_eq_one he
    rw [← hm]
    have hz : zeta N ∈ full N := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    exact (full N).pow_mem hz m
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    rw [ActualAdmissibleNormalization.odd_root_double_field_identity hN ho hw]
    exact (full N).neg_mem ((full N).pow_mem hsq ((N+1)/2))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x rfl
    exact primitive_divisor_mem N (2*N) (dvd_mul_left N 2)

end
end PaperIII.ActualCyclotomicLabels
