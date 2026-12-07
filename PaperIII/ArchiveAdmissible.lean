import PaperIII.PriorityAdmissible
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Selective adaptation of the author-supplied AxiomProver archive:
LinearAlgebra/Semisimplification.lean, Monodromy/Matrices.lean,
Monodromy/Admissible.lean. The standard matrices and exact order proof
are taken from the existing Paper III definitions. No admitted
literature theorem from the archive is imported. -/
namespace PaperIII.ArchiveAdmissible
open Matrix LemmaMonodromy
open scoped MatrixGroups
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finiteOrder_semisimple_part_of_unipotent (f : Module.End K V)
    (hf : IsNilpotent (f - 1)) :
    ∃ s : Module.End K V, s.IsSemisimple ∧ Commute f s ∧
      IsNilpotent (f - s) ∧ IsOfFinOrder s := by
  refine ⟨1, Module.End.isSemisimple_id, Commute.one_right f, hf, ?_⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩

theorem finiteOrder_semisimple_part_of_pow_eq_one [CharZero K]
    (f : Module.End K V) (n : ℕ) (hn : 0 < n) (hf : f ^ n = 1) :
    ∃ s : Module.End K V, s.IsSemisimple ∧ Commute f s ∧
      IsNilpotent (f - s) ∧ IsOfFinOrder s := by
  have hs : f.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : K) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree
    (by simpa using sub_eq_zero.mpr hf)
  refine ⟨f, hs, Commute.refl f, ?_, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hf⟩⟩
  rw [sub_self]
  exact ⟨1, zero_pow Nat.one_ne_zero⟩

theorem invariant_submodule_eq_bot_or_top (t : K) (ht : t ≠ 2)
    (W : Submodule K (Fin 2 → K))
    (h₀ : ∀ v ∈ W, U0 *ᵥ v ∈ W) (h₁ : ∀ v ∈ W, U1 t *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hW
    apply le_antisymm ?_ bot_le
    intro v hv
    rw [h v hv]
    exact Submodule.zero_mem _
  obtain ⟨v, hv, hv0⟩ := hex
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have he₀ : e₀ ∈ W := by
    by_cases hv1 : v 1 = 0
    · have hv00 : v 0 ≠ 0 := by
        intro h
        apply hv0
        ext i
        fin_cases i <;> simp [h, hv1]
      have h := W.smul_mem (v 0)⁻¹ hv
      convert h using 1
      ext i
      fin_cases i <;> simp [e₀, hv00, hv1]
    · have h := W.smul_mem (v 1)⁻¹ (W.sub_mem (h₀ v hv) hv)
      convert h using 1
      ext i
      fin_cases i <;> simp [e₀, U0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail, hv1]
  have he₁ : e₁ ∈ W := by
    have h := W.smul_mem (t - 2)⁻¹ (W.sub_mem (h₁ e₀ he₀) he₀)
    convert h using 1
    ext i
    fin_cases i <;> simp [e₀, e₁, U1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail, sub_ne_zero.mpr ht]
  apply le_antisymm le_top
  intro w _
  have h := W.add_mem (W.smul_mem (w 0) he₀) (W.smul_mem (w 1) he₁)
  convert h using 1
  ext i
  fin_cases i <;> simp [e₀, e₁]

/-- Actual ordered special-linear triple, using the manuscript matrices. -/
def standardTriple {R : Type*} [CommRing R] (t : R) : Fin 3 → SL(2, R) :=
  ![⟨U0, (triple_det t).1⟩, ⟨U1 t, (triple_det t).2.1⟩,
    ⟨Uinf t, (triple_det t).2.2⟩]

/-- Algebraic admissibility conditions from the archive's transcription
of Darmon Definition 2.3. Geometric local conjugacy is a separate gate. -/
structure AdmissibleTriple {K : Type*} [Field K] [CharZero K]
    (T : Fin 3 → SL(2, K)) : Prop where
  semisimple_parts : ∀ j, ∃ s : Module.End K (Fin 2 → K),
    s.IsSemisimple ∧ Commute (Matrix.toLinAlgEquiv' (T j : Matrix (Fin 2) (Fin 2) K)) s ∧
      IsNilpotent (Matrix.toLinAlgEquiv' (T j : Matrix (Fin 2) (Fin 2) K) - s) ∧ IsOfFinOrder s
  irreducible : ∀ W : Submodule K (Fin 2 → K),
    (∀ g ∈ Subgroup.closure (Set.range T), ∀ v ∈ W,
      (g : Matrix (Fin 2) (Fin 2) K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  product_eq_one : T 0 * T 1 * T 2 = 1

theorem matrix_finiteOrder_semisimple_part_of_unipotent
    (M : Matrix (Fin 2) (Fin 2) K) (hM : (M - 1) ^ 2 = 0) :
    ∃ s : Module.End K (Fin 2 → K), s.IsSemisimple ∧
      Commute (Matrix.toLinAlgEquiv' M) s ∧
      IsNilpotent (Matrix.toLinAlgEquiv' M - s) ∧ IsOfFinOrder s := by
  apply finiteOrder_semisimple_part_of_unipotent
  refine ⟨2, ?_⟩
  simpa only [map_pow, map_sub, map_one, map_zero] using
    congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _) hM

theorem standardTriple_admissible_of_pow [CharZero K]
    (t : K) (ht : t ≠ 2) (N : ℕ) (hN : 0 < N) (hpow : Uinf t ^ N = 1) :
    AdmissibleTriple (standardTriple t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact matrix_finiteOrder_semisimple_part_of_unipotent U0 (unipotent_U0 (R := K)).2
    · exact matrix_finiteOrder_semisimple_part_of_unipotent (U1 t) (unipotent_U1 t ht).2
    · apply finiteOrder_semisimple_part_of_pow_eq_one _ N hN
      change Matrix.toLinAlgEquiv' (Uinf t) ^ N = 1
      simpa only [map_pow, map_one] using
        congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _) hpow
  · intro W hW
    apply invariant_submodule_eq_bot_or_top t ht W
    · intro v hv
      exact hW (standardTriple t 0) (Subgroup.subset_closure ⟨0, rfl⟩) v hv
    · intro v hv
      exact hW (standardTriple t 1) (Subgroup.subset_closure ⟨1, rfl⟩) v hv
  · apply Subtype.ext
    exact triple_product t

theorem standardTriple_admissible [CharZero K] {N : ℕ} (hN : 3 ≤ N)
    {z : K} (hz : IsPrimitiveRoot z N) {m : ℕ} (hm : m.Coprime N) :
    AdmissibleTriple (standardTriple (z ^ m + z⁻¹ ^ m)) := by
  apply standardTriple_admissible_of_pow _ (PriorityAdmissible.tau_ne_two hN hz hm) N (by omega)
  have h := pow_orderOf_eq_one (Uinf (z ^ m + z⁻¹ ^ m))
  rwa [PriorityAdmissible.exact_infinity_order hN hz hm] at h

end
end PaperIII.ArchiveAdmissible
