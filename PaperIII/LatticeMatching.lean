import PaperIII.LatticeTransport

namespace PaperIII.Revised62
open AdjacentLatticeQuotients
universe u v
variable {S : Type v} [Ring S] {M : Type u} [AddCommGroup M] [Module S M]

structure Piece (S : Type v) [Ring S] where
  space : Type u
  [add : AddCommGroup space]
  [mod : Module S space]

attribute [instance] Piece.add Piece.mod

def pieceIso (S : Type v) [Ring S] : Setoid (Piece.{u,v} S) where
  r A B := Nonempty (A.space ≃ₗ[S] B.space)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl _ _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

def tag (s : CompositionSeries (Submodule S M)) (i : Fin s.length) :
    Quotient (pieceIso.{u,v} S) :=
  Quotient.mk _ { space := compositionFactor s i }

theorem tag_card (s : CompositionSeries (Submodule S M)) (A : Piece.{u,v} S) :
    Nat.card {i // tag s i = Quotient.mk (pieceIso S) A} =
      factorMultiplicity A.space s := by
  classical
  have he (i : Fin s.length) :
      tag s i = Quotient.mk (pieceIso S) A ↔
        Nonempty (compositionFactor s i ≃ₗ[S] A.space) := by
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  simp_rw [he]
  rw [Nat.card_eq_fintype_card]
  rfl

theorem lattice_graded_equiv (f : M →ₗ[S] M) (hf : Function.Injective f)
    (small large gap : CompositionSeries (Submodule S M))
    (ha : small.head = gap.head.map f) (hb : small.last = gap.head)
    (hc : large.head = gap.last.map f) (hd : large.last = gap.last) :
    Nonempty ((∀ i : Fin small.length, compositionFactor small i) ≃ₗ[S]
      (∀ j : Fin large.length, compositionFactor large j)) := by
  classical
  have eqc (q : Quotient (pieceIso.{u,v} S)) :
      Fintype.card {i // tag small i = q} = Fintype.card {j // tag large j = q} := by
    obtain ⟨A,rfl⟩ := Quotient.exists_rep q
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      tag_card,tag_card]
    exact lattice_multiplicity A.space f hf small large gap ha hb hc hd
  let d := fun q => Fintype.equivOfCardEq (eqc q)
  let e := Equiv.ofFiberEquiv (f := tag small) (g := tag large) d
  have same (i : Fin small.length) :
      Nonempty (compositionFactor small i ≃ₗ[S] compositionFactor large (e i)) := by
    have he : tag small i = tag large (e i) :=
      (Equiv.ofFiberEquiv_map (f := tag small) (g := tag large) d i).symm
    exact Quotient.exact he
  exact ⟨(LinearEquiv.piCongrRight (fun i => Classical.choice (same i))).trans
    (LinearEquiv.piCongrLeft S (compositionFactor large) e)⟩

end PaperIII.Revised62
