import PaperIII.AdjacentLatticeQuotients
import PaperIII.RevisedStableLatticeBases

namespace PaperIII.Revised62
open AdjacentLatticeQuotients
variable {S M R D : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [CommRing R] [Algebra R S] [AddCancelCommMonoid D]

-- Compare the two filtrations of M / pi A through A and pi M.
-- The invariant is indexed by actual intervals, allowing multiplicities.
theorem cancel_interval (pi : R)
    (hi : Function.Injective (uniformizerAction (S := S) (M := M) pi))
    (A : Submodule S M)
    (c : Submodule S M → Submodule S M → D)
    (add : ∀ X Y Z, X ≤ Y → Y ≤ Z → c X Z = c X Y + c Y Z)
    (iso : ∀ (X Y : Submodule S M), X ≤ Y → ∀ Z : Submodule S M,
      ((M ⧸ Z) ≃ₗ[S] (Y ⧸ X.comap Y.subtype)) → c X Y = c Z ⊤) :
    c (A.map (uniformizerAction (S := S) (M := M) pi)) A =
      c (uniformizerAction (S := S) (M := M) pi).range ⊤ := by
  let f := uniformizerAction (S := S) (M := M) pi
  have hA : A.map f ≤ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact A.smul_mem (algebraMap R S pi) hy
  have hB : A.map f ≤ f.range := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
    exact LinearMap.mem_range.mpr ⟨y,rfl⟩
  have e := iso (A.map f) f.range hB A (uniformizerQuotientEquiv pi hi A)
  have eq := (add (A.map f) A ⊤ hA le_top).symm.trans
    (add (A.map f) f.range ⊤ hB le_top)
  rw [e, add_comm (c A ⊤)] at eq
  exact add_right_cancel eq


/-- Multiplicity of the isomorphism class of Q among the actual successive
quotients of a composition series. No character comparison is used. -/
noncomputable def factorMultiplicity (Q : Type*) [AddCommGroup Q] [Module S Q]
    (s : CompositionSeries (Submodule S M)) : ℕ := by
  classical
  exact Fintype.card {i : Fin s.length // Nonempty (compositionFactor s i ≃ₗ[S] Q)}

/-- The actual Jordan–Hölder bijection preserves each multiplicity,
including repeated factors, for any two series of the same interval.
This is the well-definedness step for the additive interval invariant. -/
theorem factorMultiplicity_eq (Q : Type*) [AddCommGroup Q] [Module S Q]
    (s t : CompositionSeries (Submodule S M))
    (hhead : s.head = t.head) (hlast : s.last = t.last) :
    factorMultiplicity Q s = factorMultiplicity Q t := by
  classical
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s t hhead hlast
  let f : ∀ i : Fin s.length,
      compositionFactor s i ≃ₗ[S] compositionFactor t (e i) :=
    fun i => JordanHolderLattice.Iso.linearEquiv (he i)
  unfold factorMultiplicity
  apply Fintype.card_congr
  refine
    { toFun := fun i => ⟨e i.1, ⟨(f i.1).symm.trans (Classical.choice i.2)⟩⟩
      invFun := fun j => ⟨e.symm j.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hj : Nonempty (compositionFactor t (e (e.symm j.1)) ≃ₗ[S] Q) := by
      rw [show e (e.symm j.1) = j.1 from e.apply_symm_apply j.1]
      exact j.2
    exact ⟨(f (e.symm j.1)).trans (Classical.choice hj)⟩
  · intro i
    apply Subtype.ext
    exact e.symm_apply_apply i.1
  · intro j
    apply Subtype.ext
    exact e.apply_symm_apply j.1


/-- Additivity of actual composition-factor multiplicities under concatenation
of two composition series meeting at an intermediate submodule. This is
the interval-additivity step, not yet the entire stable-lattice theorem.
The factors on either side of the joining point are unchanged. -/
theorem factorMultiplicity_smash (Q : Type*) [AddCommGroup Q] [Module S Q]
    (s t : CompositionSeries (Submodule S M)) (h : s.last = t.head) :
    factorMultiplicity Q (s.smash t h) =
      factorMultiplicity Q s + factorMultiplicity Q t := by
  classical
  simp only [factorMultiplicity, Fintype.card_subtype, Finset.card_filter]
  change (∑ i : Fin (s.length + t.length),
    if Nonempty (compositionFactor (s.smash t h) i ≃ₗ[S] Q)
      then 1 else 0) = _
  rw [Fin.sum_univ_add]
  -- Transport both endpoints together so dependent quotient instances
  -- change along the same equalities as their submodules.
  let weight := fun (L U : Submodule S M) =>
    if Nonempty ((U ⧸ L.comap U.subtype) ≃ₗ[S] Q) then (1 : ℕ) else 0
  apply congrArg₂ (fun a b : ℕ => a + b)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ weight (RelSeries.smash_castAdd h i)
      (RelSeries.smash_succ_castAdd h i)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ weight (RelSeries.smash_natAdd h i)
      (RelSeries.smash_succ_natAdd h i)

/-- Additivity for any series of the full interval: combine the actual
concatenation result with the verified Jordan–Hölder invariance. -/
theorem factorMultiplicity_interval_add (Q : Type*) [AddCommGroup Q] [Module S Q]
    (s t u : CompositionSeries (Submodule S M)) (h : s.last = t.head)
    (hhead : u.head = s.head) (hlast : u.last = t.last) :
    factorMultiplicity Q u = factorMultiplicity Q s + factorMultiplicity Q t := by
  calc
    factorMultiplicity Q u = factorMultiplicity Q (s.smash t h) := by
      apply factorMultiplicity_eq
      · simpa only [RelSeries.head_smash] using hhead
      · simpa only [RelSeries.last_smash] using hlast
    _ = _ := factorMultiplicity_smash Q s t h

end PaperIII.Revised62
