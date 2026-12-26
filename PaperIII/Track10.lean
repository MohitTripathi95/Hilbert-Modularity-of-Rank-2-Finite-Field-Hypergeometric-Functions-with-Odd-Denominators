import PaperIII.IndexFiveConclusion
import PaperIII.ParallelPointCounts

-- Large image and exceptional fibres | 1.4, 8.1, 8.2, 8.4, 8.5, 8.6, 8.7
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Large85
open Revised83
open scoped commutatorElement

-- FGMR supplies the large image alternative. For its level-five
-- branch the principal congruence kernel is contained in the image.
theorem index_five_reduction {A : Type*} [Group A] (red : A →* Matˣ)
    (onto : Function.Surjective red) (H : Subgroup A)
    (level : red.ker ≤ H) (idx : H.index = 5) : (H.map red).index = 5 :=
  (H.index_map_eq onto level).trans idx

theorem abelian_restriction {Γ B : Type*} [Group Γ] [CommGroup B]
    (q : Γ →* B) (H : Subgroup Matˣ) (idx : H.index = 5)
    (r : Γ →* H) (onto : Function.Surjective r)
    {K : Type*} [Field K] (f : ZMod 5 →+* K)
    (U : Submodule K (Fin 2 → K))
    (stable : ∀ g ∈ q.ker, ∀ w ∈ U, (((r g : Matˣ) : Mat).map f).mulVec w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have inc : commutator Γ ≤ q.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change q ⁅x,y⁆ = 1
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    rw [mul_right_comm (q x) (q y),mul_inv_cancel,one_mul,mul_inv_cancel]
  apply index_five_absolute f H idx U
  intro g hg
  rw [← map_commutator_of_surjective onto] at hg
  obtain ⟨x,hx,rfl⟩ := hg
  exact stable x (inc hx)

-- Twisting the original representation to introduce -I does not change
-- the invariant subspaces, even after extension of scalars.
theorem twist_stable_iff {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (u : I → Kˣ) (r : I → V → V) :
    (∀ i, ∀ x ∈ W, (u i : K) • r i x ∈ W) ↔ (∀ i, ∀ x ∈ W, r i x ∈ W) := by
  constructor
  · intro h i x hx
    have hh := W.smul_mem ((u i : K)⁻¹) (h i x hx)
    rwa [inv_smul_smul₀ (Units.ne_zero _)] at hh
  · exact fun h i x hx => W.smul_mem _ (h i x hx)

end PaperIII.Large85
