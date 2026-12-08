import PaperIII.ActualIntegralLevelt
import PaperIII.ArchiveRigidity

/-! Track C: actual integral real cyclotomic trace and ordered triple.
The local GPRV conjugacy classes must be justified independently; the
verified archive rigidity theorem is not a proof of their geometry. -/
namespace PaperIII.Manuscript15IntegralTriple
open NumberField ManuscriptFields Matrix LemmaMonodromy
noncomputable section

def realTrace (N m : ℕ) [NeZero N] : real N :=
  ⟨zeta N^m+(zeta N)⁻¹^m,
    NearTermFields.trace_power_mem (zeta N) ((zeta_primitive N).ne_zero (NeZero.ne N)) m⟩

theorem realTrace_integral (N m : ℕ) [NeZero N] :
    IsIntegral ℤ (realTrace N m) := by
  apply (isIntegral_algHom_iff ((real N).val.restrictScalars ℤ) (real N).val.injective).mp
  change IsIntegral ℤ (zeta N^m+(zeta N)⁻¹^m)
  exact ActualAdmissibleNormalization.primitive_triple_trace_integral (NeZero.pos N) (zeta_primitive N)

def realTraceInteger (N m : ℕ) [NeZero N] : 𝓞 (real N) :=
  ⟨realTrace N m,realTrace_integral N m⟩

theorem integral_real_triple (N m : ℕ) [NeZero N] :
    let t := realTraceInteger N m
    ((U0 : Matrix (Fin 2) (Fin 2) (𝓞 (real N))).det = 1 ∧
      (U1 t).det = 1 ∧ (Uinf t).det = 1) ∧
    U0 * U1 t * Uinf t = 1 := by
  dsimp
  exact ⟨triple_det _,triple_product _⟩

theorem real_trace_embedding (N m : ℕ) [NeZero N] (hm : m.Coprime N) :
    ActualCyclotomicLabels.labelledEmbedding N m hm (realTrace N 1) =
      root N^m+(root N)⁻¹^m := by
  have h : realTrace N 1 = ActualCyclotomicLabels.tau N := by
    apply Subtype.ext
    simp [realTrace,ActualCyclotomicLabels.tau]
  rw [h,ActualCyclotomicLabels.labelled_tau]

theorem real_trace_admissible (N m : ℕ) [NeZero N] (hN : 3 ≤ N) (hm : m.Coprime N) :
    ArchiveAdmissible.AdmissibleTriple (ArchiveAdmissible.standardTriple (realTrace N m)) := by
  let i := IntermediateField.inclusion (real_le_full N)
  have ht : i (realTrace N m) = root N^m+(root N)⁻¹^m := rfl
  have hne : realTrace N m ≠ 2 := by
    intro h
    have hh := congrArg i h
    rw [ht,map_ofNat] at hh
    exact PriorityAdmissible.tau_ne_two hN (root_primitive N) hm hh
  apply ArchiveAdmissible.standardTriple_admissible_of_pow _ hne N (by omega)
  have hh := pow_orderOf_eq_one (Uinf (root N^m+(root N)⁻¹^m))
  rw [PriorityAdmissible.exact_infinity_order hN (root_primitive N) hm] at hh
  have hmapped : (Uinf (realTrace N m)^N).map i.toRingHom =
      (1 : Matrix (Fin 2) (Fin 2) (full N)) := by
    rw [Matrix.map_pow,(coefficient_map i.toRingHom (realTrace N m)).2.2]
    change Uinf (i (realTrace N m))^N = 1
    rw [ht,hh]
  apply Matrix.ext
  intro a b
  apply i.injective
  have h := congrFun (congrFun hmapped a) b
  by_cases hab : a = b <;>
    simpa only [Matrix.map_apply,Matrix.one_apply,hab,if_true,if_false,map_one,map_zero] using h

end
end PaperIII.Manuscript15IntegralTriple
