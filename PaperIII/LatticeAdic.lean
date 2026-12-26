import PaperIII.LatticeSpecialization
import PaperIII.LatticeExtension
import PaperIII.LatticeResidue

namespace PaperIII.Revised62
open AdjacentLatticeQuotients ValuativeRel Valued.integer IsLocalRing

-- The group ring acts on the two common-field spaces. The conclusion
-- records both residue linearity and compatibility with every group element.
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem adic_graded_comparison {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type*} [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    {Γ : Type*} [Group Γ] {V W : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [TopologicalSpace W]
    [Module E V] [ContinuousSMul E V]
    [Module (MonoidAlgebra 𝒪[E] Γ) V] [Module (MonoidAlgebra 𝒪[E] Γ) W]
    (e : W ≃L[MonoidAlgebra 𝒪[E] Γ] V)
    (pi : 𝒪[E]) (hp : maximalIdeal 𝒪[E] = Ideal.span {pi})
    (hne : (pi : E) ≠ 0)
    (compat : ∀ x : V, (pi : E) • x = algebraMap 𝒪[E] (MonoidAlgebra 𝒪[E] Γ) pi • x)
    (A : Submodule (MonoidAlgebra 𝒪[E] Γ) V)
    (D : Submodule (MonoidAlgebra 𝒪[E] Γ) W)
    (ca : IsCompact (A : Set V)) (cd : IsCompact (D : Set W))
    (oa : IsOpen (A : Set V)) (od : IsOpen (D : Set W)) :
    let B := D.map e.toLinearEquiv.toLinearMap
    let M := A ⊔ B
    let a := A.comap M.subtype
    let b := B.comap M.subtype
    let f := uniformizerAction (S := MonoidAlgebra 𝒪[E] Γ) (M := ↥M) pi
    ∃ s t : CompositionSeries (Submodule (MonoidAlgebra 𝒪[E] Γ) M),
      s.head = a.map f ∧ s.last = a ∧ t.head = b.map f ∧ t.last = b ∧
      ∃ (hx : ∀ x : ∀ i : Fin s.length, compositionFactor s i, algebraMap 𝒪[E] (MonoidAlgebra 𝒪[E] Γ) pi • x = 0)
        (hy : ∀ y : ∀ j : Fin t.length, compositionFactor t j, algebraMap 𝒪[E] (MonoidAlgebra 𝒪[E] Γ) pi • y = 0),
        letI := residueModule (S := MonoidAlgebra 𝒪[E] Γ) pi hp hx
        letI := residueModule (S := MonoidAlgebra 𝒪[E] Γ) pi hp hy
        ∃ d : (∀ i : Fin s.length, compositionFactor s i) ≃ₗ[ResidueField 𝒪[E]]
            (∀ j : Fin t.length, compositionFactor t j),
          ∀ (r : (MonoidAlgebra 𝒪[E] Γ)) (x : ∀ i : Fin s.length, compositionFactor s i), d (r • x) = r • d x := by
  obtain ⟨s,t,hs,ls,ht,lt,hx,hy,⟨c⟩⟩ :=
    isomorphic_lattice_comparison (S := MonoidAlgebra 𝒪[E] Γ) e pi (scalarHomeo (pi : E) hne) compat A D ca cd oa od
  refine ⟨s,t,hs,ls,ht,lt,hx,hy,?_⟩
  obtain ⟨d,_,hd⟩ := residue_equivalence (S := MonoidAlgebra 𝒪[E] Γ) pi hp hx hy c
  exact ⟨d,hd⟩

end PaperIII.Revised62
