import PaperIII.LatticeMatching
import Mathlib

namespace PaperIII.Revised62
open AdjacentLatticeQuotients
variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

theorem finite_interval_series (A B : Submodule S M) (hab : A ≤ B)
    (fin : (Set.Icc A B).Finite) :
    ∃ s : CompositionSeries (Submodule S M), s.head = A ∧ s.last = B := by
  classical
  by_cases e : A = B
  · subst B
    exact ⟨RelSeries.singleton _ A,rfl,rfl⟩
  by_cases h : ∃ C, A < C ∧ C < B
  · obtain ⟨C,l,r⟩ := h
    have sub₁ : Set.Icc A C ⊂ Set.Icc A B :=
      ⟨fun _ hx => ⟨hx.1,hx.2.trans r.le⟩,
        fun hh => r.not_ge (hh (show B ∈ Set.Icc A B from ⟨hab,le_rfl⟩)).2⟩
    have sub₂ : Set.Icc C B ⊂ Set.Icc A B :=
      ⟨fun _ hx => ⟨l.le.trans hx.1,hx.2⟩,
        fun hh => l.not_ge (hh (show A ∈ Set.Icc A B from ⟨le_rfl,hab⟩)).1⟩
    obtain ⟨s,hs,es⟩ := finite_interval_series A C l.le (fin.subset sub₁.1)
    obtain ⟨t,ht,et⟩ := finite_interval_series C B r.le (fin.subset sub₂.1)
    refine ⟨s.smash t (es.trans ht.symm),?_,?_⟩
    · simpa only [RelSeries.head_smash] using hs
    · simpa only [RelSeries.last_smash] using et
  · have cov : A ⋖ B := ⟨lt_of_le_of_ne hab e,fun C l r => h ⟨C,l,r⟩⟩
    let s : CompositionSeries (Submodule S M) := RelSeries.singleton _ A
    have hs : s.head = A := rfl
    have hl : s.last = A := rfl
    have step : (s.last, B) ∈
        {p : Submodule S M × Submodule S M | JordanHolderLattice.IsMaximal p.1 p.2} := by
      change s.last ⋖ B
      rw [hl]
      exact cov
    refine ⟨s.snoc B step, ?_, ?_⟩
    · simpa only [RelSeries.head_snoc] using hs
    · exact RelSeries.last_snoc s B step
termination_by (Set.Icc A B).ncard
decreasing_by
  · exact Set.ncard_lt_ncard sub₁ fin
  · exact Set.ncard_lt_ncard sub₂ fin

theorem above_finite (A : Submodule S M) [Finite (M ⧸ A)] :
    (Set.Ici A).Finite := by
  classical
  let F : Submodule S M → Set (M ⧸ A) := fun X => (X.map A.mkQ : Set (M ⧸ A))
  apply Set.Finite.of_injOn (f := F) (t := Set.univ) (fun _ _ => Set.mem_univ _)
  · intro X hx Y hy eq
    have hm : X.map A.mkQ = Y.map A.mkQ := SetLike.coe_injective eq
    have e := congrArg (Submodule.comap A.mkQ) hm
    simpa only [Submodule.comap_map_mkQ,sup_eq_right.mpr (show A ≤ X from hx),
      sup_eq_right.mpr (show A ≤ Y from hy)] using e
  · exact Set.finite_univ

-- M is the sum of the two stable lattices in the common representation.
-- Use intervals inside M, so no scalar extension of the group algebra
-- or arbitrary choice of bases occurs in the factor comparison.
theorem two_lattice_reductions (f : M →ₗ[S] M) (hf : Function.Injective f)
    (A B : Submodule S M)
    (ha : A.map f ≤ A) (hb : B.map f ≤ B)
    [Finite (M ⧸ A.map f)] [Finite (M ⧸ B.map f)] :
    ∃ s t : CompositionSeries (Submodule S M),
      s.head = A.map f ∧ s.last = A ∧ t.head = B.map f ∧ t.last = B ∧
      Nonempty ((∀ i : Fin s.length, compositionFactor s i) ≃ₗ[S]
        (∀ j : Fin t.length, compositionFactor t j)) := by
  have fa := above_finite (A.map f)
  have fb := above_finite (B.map f)
  obtain ⟨s,hs,ls⟩ := finite_interval_series _ _ ha (fa.subset fun _ hx => hx.1)
  obtain ⟨t,ht,lt⟩ := finite_interval_series _ _ hb (fb.subset fun _ hx => hx.1)
  obtain ⟨u,hu,lu⟩ := finite_interval_series ((⊤ : Submodule S M).map f) ⊤ le_top
    (fa.subset fun _ hx => (Submodule.map_mono (show A ≤ ⊤ from le_top)).trans hx.1)
  obtain ⟨x,hx,lx⟩ := finite_interval_series A ⊤ le_top (fa.subset fun _ h => ha.trans h.1)
  obtain ⟨y,hy,ly⟩ := finite_interval_series B ⊤ le_top (fb.subset fun _ h => hb.trans h.1)
  obtain ⟨e⟩ := lattice_graded_equiv f hf s u x (by rw [hs,hx]) (ls.trans hx.symm)
    (by rw [hu,lx]) (lu.trans lx.symm)
  obtain ⟨d⟩ := lattice_graded_equiv f hf t u y (by rw [ht,hy]) (lt.trans hy.symm)
    (by rw [hu,ly]) (lu.trans ly.symm)
  exact ⟨s,t,hs,ls,ht,lt,⟨e.trans d.symm⟩⟩

end PaperIII.Revised62
