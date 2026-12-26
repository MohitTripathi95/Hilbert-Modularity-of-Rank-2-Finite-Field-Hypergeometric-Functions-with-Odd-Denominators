import PaperIII.LatticeConclusion

namespace PaperIII.Revised62
open AdjacentLatticeQuotients
variable {R S V : Type*} [CommRing R] [Ring S] [Algebra R S]
  [AddCommGroup V] [Module S V]

-- The graded module is annihilated by the scalar, so the equivariant
-- comparison descends to the residue action on every simple factor.
theorem kills_graded (pi : R) (A : Submodule S V)
    (s : CompositionSeries (Submodule S V))
    (hs : s.head = A.map (uniformizerAction pi)) (ls : s.last = A)
    (x : ∀ i : Fin s.length, compositionFactor s i) :
    algebraMap R S pi • x = 0 := by
  funext i
  change algebraMap R S pi • x i = (0 : compositionFactor s i)
  let P := (s i.castSucc).comap (s i.succ).subtype
  obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective P (x i)
  rw [← hv]
  change (Submodule.Quotient.mk (algebraMap R S pi • v) : (s i.succ) ⧸ P) = 0
  apply (Submodule.Quotient.mk_eq_zero P).mpr
  have h : s i.succ ≤ A := by
    rw [← ls]
    exact CompositionSeries.le_last _
  have l : A.map (uniformizerAction pi) ≤ s i.castSucc := by
    rw [← hs]
    exact CompositionSeries.head_le _
  change algebraMap R S pi • v.val ∈ s i.castSucc
  exact l (Submodule.mem_map.mpr ⟨v.val,h v.property,rfl⟩)

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem finite_open_quotient [CompactSpace V] (P : Submodule S V)
    (ho : IsOpen (P : Set V)) : Finite (V ⧸ P) := by
  classical
  let U : V → Set V := fun y => {x | x - y ∈ P}
  have op : ∀ y, IsOpen (U y) := fun y =>
    ho.preimage (show Continuous (fun x : V => x - y) from continuous_id.sub continuous_const)
  have cover : Set.univ ⊆ ⋃ y, U y := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x - x ∈ P by simp⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op cover
  apply Finite.of_surjective (fun y : ↥t => P.mkQ y.val)
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective P z
  obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y,hy⟩,((Submodule.Quotient.eq P).mpr h).symm⟩

theorem scaled_open_in_sum (pi : R)
    (inj : Function.Injective (uniformizerAction (S := S) (M := V) pi))
    (op : IsOpenMap (uniformizerAction (S := S) (M := V) pi))
    (A M : Submodule S V) (le : A ≤ M) (ha : IsOpen (A : Set V)) :
    IsOpen (((A.comap M.subtype).map (uniformizerAction pi)) : Set M) := by
  let f := uniformizerAction (S := S) (M := V) pi
  have eq : (((A.comap M.subtype).map (uniformizerAction pi)) : Set M) =
      Subtype.val ⁻¹' (f '' (A : Set V)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,h⟩
      exact Submodule.mem_map.mpr ⟨⟨y,le hy⟩,hy,Subtype.ext h⟩
  rw [eq]
  exact (op _ ha).preimage continuous_subtype_val

-- S may be the integral group ring. The two lattices live in the
-- common representation over the comparison field.
theorem compact_open_comparison (pi : R)
    (inj : Function.Injective (uniformizerAction (S := S) (M := V) pi))
    (op : IsOpenMap (uniformizerAction (S := S) (M := V) pi))
    (A B : Submodule S V)
    (ca : IsCompact (A : Set V)) (cb : IsCompact (B : Set V))
    (oa : IsOpen (A : Set V)) (ob : IsOpen (B : Set V)) :
    let M := A ⊔ B
    let a := A.comap M.subtype
    let b := B.comap M.subtype
    let f := uniformizerAction (S := S) (M := ↥M) pi
    ∃ s t : CompositionSeries (Submodule S M),
      s.head = a.map f ∧ s.last = a ∧ t.head = b.map f ∧ t.last = b ∧
      (∀ x : ∀ i : Fin s.length, compositionFactor s i, algebraMap R S pi • x = 0) ∧
      (∀ y : ∀ j : Fin t.length, compositionFactor t j, algebraMap R S pi • y = 0) ∧
      Nonempty ((∀ i : Fin s.length, compositionFactor s i) ≃ₗ[S]
        (∀ j : Fin t.length, compositionFactor t j)) := by
  let M := A ⊔ B
  let a := A.comap M.subtype
  let b := B.comap M.subtype
  let f := uniformizerAction (S := S) (M := ↥M) pi
  have cm : IsCompact (M : Set V) := by
    have eq : (M : Set V) = (fun p : V × V => p.1 + p.2) '' ((A : Set V) ×ˢ (B : Set V)) := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp h
        exact ⟨(y,z),⟨hy,hz⟩,e⟩
      · rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
        exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,rfl⟩
    rw [eq]
    exact (ca.prod cb).image (continuous_fst.add continuous_snd)
  letI : CompactSpace ↥M := isCompact_iff_compactSpace.mp cm
  letI : Finite (↥M ⧸ a.map f) :=
    finite_open_quotient _ (scaled_open_in_sum pi inj op A M le_sup_left oa)
  letI : Finite (↥M ⧸ b.map f) :=
    finite_open_quotient _ (scaled_open_in_sum pi inj op B M le_sup_right ob)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have stable : ∀ C : Submodule S M, C.map f ≤ C := by
    intro C x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact C.smul_mem (algebraMap R S pi) hy
  obtain ⟨s,t,hs,ls,ht,lt,e⟩ := two_lattice_reductions f hf a b (stable a) (stable b)
  exact ⟨s,t,hs,ls,ht,lt,kills_graded pi a s hs ls,kills_graded pi b t ht lt,e⟩

-- Transport across an equivariant isomorphism after scalar extension.
theorem isomorphic_lattice_comparison {W : Type*} [AddCommGroup W] [Module S W]
    [TopologicalSpace W] (e : W ≃L[S] V)
    (pi : R) (u : V ≃ₜ V)
    (hu : ∀ x, u x = algebraMap R S pi • x)
    (A : Submodule S V) (D : Submodule S W)
    (ca : IsCompact (A : Set V)) (cd : IsCompact (D : Set W))
    (oa : IsOpen (A : Set V)) (od : IsOpen (D : Set W)) :
    let B := D.map e.toLinearEquiv.toLinearMap
    let M := A ⊔ B
    let a := A.comap M.subtype
    let b := B.comap M.subtype
    let f := uniformizerAction (S := S) (M := ↥M) pi
    ∃ s t : CompositionSeries (Submodule S M),
      s.head = a.map f ∧ s.last = a ∧ t.head = b.map f ∧ t.last = b ∧
      (∀ x : ∀ i : Fin s.length, compositionFactor s i, algebraMap R S pi • x = 0) ∧
      (∀ y : ∀ j : Fin t.length, compositionFactor t j, algebraMap R S pi • y = 0) ∧
      Nonempty ((∀ i : Fin s.length, compositionFactor s i) ≃ₗ[S]
        (∀ j : Fin t.length, compositionFactor t j)) := by
  have he : (⇑u : V → V) = ⇑(uniformizerAction (S := S) (M := V) pi) := funext hu
  have hi := u.injective
  have ho := u.isOpenMap
  rw [he] at hi ho
  exact compact_open_comparison pi hi ho A (D.map e.toLinearEquiv.toLinearMap)
    ca (cd.image e.continuous) oa (e.toHomeomorph.isOpenMap _ od)

end PaperIII.Revised62
