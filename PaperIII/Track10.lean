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

namespace PaperIII.Large85
open Revised83

/-- Apply the verified index-five classification to the actual image
after reduction of a congruence-level representation. No surjectivity
onto the reduced subgroup is assumed separately: it follows from the
original image and the definition of its reduced image. The full
FGMR image alternative and its geometric hypotheses remain external. -/
theorem index_five_congruence_abelian_restriction
    {A Γ B : Type*} [Group A] [Group Γ] [CommGroup B]
    (red : A →* Matˣ) (hred : Function.Surjective red)
    (H : Subgroup A) (hlevel : red.ker ≤ H) (hindex : H.index = 5)
    (r : Γ →* H) (hr : Function.Surjective r) (q : Γ →* B)
    {K : Type*} [Field K] (f : ZMod 5 →+* K)
    (U : Submodule K (Fin 2 → K))
    (stable : ∀ g ∈ q.ker, ∀ w ∈ U,
      ((red (r g : A) : Mat).map f).mulVec w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let J := H.map red
  have hj : J.index = 5 := index_five_reduction red hred H hlevel hindex
  let s : Γ →* J :=
    (red.comp (H.subtype.comp r)).codRestrict J
      (fun g => ⟨(r g : A), (r g).property, rfl⟩)
  have hs : Function.Surjective s := by
    intro x
    obtain ⟨a,ha,he⟩ := x.property
    obtain ⟨g,hg⟩ := hr ⟨a,ha⟩
    refine ⟨g,Subtype.ext ?_⟩
    change red (r g : A) = (x : Matˣ)
    rw [hg]
    exact he
  apply abelian_restriction q J hj s hs f U
  intro g hg w hw
  exact stable g hg w hw

end PaperIII.Large85
