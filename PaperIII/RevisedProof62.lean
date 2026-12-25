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

end PaperIII.Revised62
