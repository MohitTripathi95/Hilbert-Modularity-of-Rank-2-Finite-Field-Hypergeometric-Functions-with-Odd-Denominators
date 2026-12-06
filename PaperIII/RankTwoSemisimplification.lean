import PaperIII.CoefficientDescent
import Mathlib.LinearAlgebra.Determinant
/-! Shared rank-two semisimplification for manuscript lemmas 34 and 38.
The reducible case is the direct sum of the actual invariant line and
its actual quotient, not a determinant-equality assumption. -/
namespace PaperIII.RankTwoSemisimplification
noncomputable section
variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def quotientRep (r : Representation k G V) (U : Subrepresentation r) :
    Representation k G (V ⧸ U.toSubmodule) where
  toFun g := U.toSubmodule.mapQ U.toSubmodule (r g) (U.apply_mem_toSubmodule g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective U.toSubmodule x
    simp [Module.End.one_eq_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective U.toSubmodule x
    simp [Module.End.mul_apply,map_mul]

def gradedRep (r : Representation k G V) (U : Subrepresentation r) :
    Representation k G (U.toSubmodule × (V ⧸ U.toSubmodule)) :=
  U.toRepresentation.prod (quotientRep r U)

def Intertwines (r : Representation k G V) (s : Representation k G W)
    (e : V ≃ₗ[k] W) : Prop := ∀ g v, e (r g v) = s g (e v)

theorem intertwines_det (r : Representation k G V) (s : Representation k G W)
    (e : V ≃ₗ[k] W) (h : Intertwines r s e) (g : G) :
    (r g).det = (s g).det := by
  have he : s g = e.toLinearMap.comp ((r g).comp e.symm.toLinearMap) := by
    ext v
    change s g v = e (r g (e.symm v))
    rw [h,e.apply_symm_apply]
  rw [he]
  exact (LinearMap.det_conj (r g) e).symm

theorem proper_subrep_dims [FiniteDimensional k V] (r : Representation k G V)
    (hdim : Module.finrank k V = 2) (U : Subrepresentation r)
    (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    Module.finrank k U.toSubmodule = 1 ∧
      Module.finrank k (V ⧸ U.toSubmodule) = 1 := by
  have hbot : U.toSubmodule ≠ ⊥ := fun h => h0 (Subrepresentation.toSubmodule_injective h)
  have htop : U.toSubmodule ≠ ⊤ := fun h => h1 (Subrepresentation.toSubmodule_injective h)
  have hn : Module.finrank k U.toSubmodule ≠ 0 := by
    intro hz
    exact hbot (Submodule.finrank_eq_zero.mp hz)
  have hlt := Submodule.finrank_lt htop
  have hsum := U.toSubmodule.finrank_quotient_add_finrank
  omega

/-- An actual rank-two associated graded realization in an arbitrary
basis: one simple factor or an invariant line and its simple quotient. -/
def IsSemisimplification (r : Representation k G V) (s : Representation k G W) : Prop :=
  (Representation.IsIrreducible r ∧ ∃ e : V ≃ₗ[k] W, Intertwines r s e) ∨
  ∃ U : Subrepresentation r, Module.finrank k U.toSubmodule = 1 ∧
    Module.finrank k (V ⧸ U.toSubmodule) = 1 ∧
    ∃ e : (U.toSubmodule × (V ⧸ U.toSubmodule)) ≃ₗ[k] W,
      Intertwines (gradedRep r U) s e

theorem graded_det [FiniteDimensional k V] (r : Representation k G V)
    (U : Subrepresentation r) (g : G) : (r g).det = (gradedRep r U g).det := by
  rw [LinearMap.det_eq_det_mul_det U.toSubmodule (r g) (U.apply_mem_toSubmodule g)]
  change _ = ((U.toRepresentation g).prodMap (quotientRep r U g)).det
  rw [LinearMap.det_prodMap]
  rfl

theorem semisimplification_det [FiniteDimensional k V]
    (r : Representation k G V) (s : Representation k G W)
    (h : IsSemisimplification r s) (g : G) : (r g).det = (s g).det := by
  rcases h with ⟨_,e,he⟩ | ⟨U,_,_,e,he⟩
  · exact intertwines_det r s e he g
  · exact (graded_det r U g).trans (intertwines_det (gradedRep r U) s e he g)

theorem irreducible_semisimplification_lifts
    (r : Representation k G V) (s : Representation k G W)
    [Representation.IsIrreducible s] (h : IsSemisimplification r s) :
    Representation.IsIrreducible r ∧ ∃ e : V ≃ₗ[k] W, Intertwines r s e := by
  rcases h with h | ⟨U,hu,hq,e,he⟩
  · exact h
  · exfalso
    let Q := V ⧸ U.toSubmodule
    letI : Nontrivial U.toSubmodule := Module.nontrivial_of_finrank_pos (by rw [hu]; decide)
    letI : Nontrivial Q := Module.nontrivial_of_finrank_pos (by change 0 < Module.finrank k (V ⧸ U.toSubmodule); rw [hq]; decide)
    let f : W →ₗ[k] Q := (LinearMap.snd k U.toSubmodule Q).comp e.symm.toLinearMap
    let S : Subrepresentation s :=
      { toSubmodule := LinearMap.ker f
        apply_mem_toSubmodule := by
          intro g v hv
          obtain ⟨x,rfl⟩ := e.surjective v
          change (e.symm (e x)).2 = 0 at hv
          rw [e.symm_apply_apply] at hv
          change (e.symm (s g (e x))).2 = 0
          rw [← he g x,e.symm_apply_apply]
          change quotientRep r U g x.2 = 0
          rw [hv,map_zero] }
    rcases eq_bot_or_eq_top S with hS | hS
    · obtain ⟨x,hx⟩ := exists_ne (0 : U.toSubmodule)
      have hm : e (x,0) ∈ S.toSubmodule := by
        change (e.symm (e (x,0))).2 = 0
        rw [e.symm_apply_apply]
      rw [hS] at hm
      have hz : e (x,0) = 0 := hm
      have hz' : (x,(0:Q)) = 0 := e.injective (by simpa only [map_zero] using hz)
      exact hx (congrArg Prod.fst hz')
    · obtain ⟨y,hy⟩ := exists_ne (0 : Q)
      have hm : e (0,y) ∈ S.toSubmodule := by rw [hS]; trivial
      change (e.symm (e (0,y))).2 = 0 at hm
      rw [e.symm_apply_apply] at hm
      exact hy hm

end
end PaperIII.RankTwoSemisimplification
