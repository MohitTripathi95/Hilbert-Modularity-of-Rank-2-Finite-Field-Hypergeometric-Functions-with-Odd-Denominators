import PaperIII.RevisedTwistContinuity
import PaperIII.RevisedSemisimpleRestriction
import PaperIII.ActualEdgeFieldEquality
import Mathlib

namespace PaperIII.Revised210
open scoped MonoidAlgebra
universe u
variable {S : Type*} [Ring S]

-- A filtration may be split in stages, ending in the same graded module.
inductive Grading (S : Type*) [Ring S] (N : Type u) [AddCommGroup N] [Module S N] :
    (M : Type u) → [AddCommGroup M] → [Module S M] → Prop where
  | finish {M : Type u} [AddCommGroup M] [Module S M] (e : M ≃ₗ[S] N) :
      Grading S N M
  | split {M : Type u} [AddCommGroup M] [Module S M] (U : Submodule S M)
      (next : Grading S N (U × (M ⧸ U))) : Grading S N M

theorem recover {M N : Type u} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : Grading S N M) :
    IsSemisimpleModule S M → Nonempty (M ≃ₗ[S] N) := by
  induction h with
  | finish e => exact fun _ => ⟨e⟩
  | @split M _ _ U _ ih =>
    intro hs
    letI : IsSemisimpleModule S M := hs
    obtain ⟨P,hP⟩ := exists_isCompl U
    let f : (U × (M ⧸ U)) ≃ₗ[S] M :=
      ((LinearEquiv.refl S U).prodCongr (U.quotientEquivOfIsCompl P hP)).trans
        (U.prodEquivOfIsCompl P hP)
    obtain ⟨e⟩ := ih (IsSemisimpleModule.congr f)
    exact ⟨f.symm.trans e⟩

variable {k G : Type*} [Field k] [Group G] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

set_option backward.isDefEq.respectTransparency false in
theorem descent [FiniteDimensional k V] [FiniteDimensional k W]
    (H : Subgroup G) [H.Normal]
    (r : Representation k G V) (s : Representation k G W)
    [Representation.IsIrreducible r]
    [IsSemisimpleModule k[G] r.asModule] [IsSemisimpleModule k[G] s.asModule]
    (hQ : ∀ q : G ⧸ H, q * q = 1)
    (N : Type u) [AddCommGroup N] [Module k[H] N]
    (hr : Grading k[H] N (Representation.asModule (r.comp H.subtype)))
    (hs : Grading k[H] N (Representation.asModule (s.comp H.subtype))) :
    ∃ (e : W ≃ₗ[k] V) (η : (G ⧸ H) →* kˣ),
      (∀ q, η q = 1 ∨ η q = -1) ∧
      ∀ g w, r g (e w) = (η (QuotientGroup.mk' H g) : k) • e (s g w) := by
  obtain ⟨a⟩ := recover hr (RevisedElementaryDescent.actual_normal_restriction_of_semisimple H r)
  obtain ⟨b⟩ := recover hs (RevisedElementaryDescent.actual_normal_restriction_of_semisimple H s)
  let f := b.trans a.symm
  let T := (Representation.IntertwiningMap.equivLinearMapAsModule
    (s.comp H.subtype) (r.comp H.subtype)).symm f.toLinearMap
  exact RevisedElementaryDescent.actual_twist_from_restricted_equivalence H r s hQ
    (T.ofBijective (by exact f.bijective))

theorem sign_continuous {B : Type*} [Group B] [TopologicalSpace B]
    [DiscreteTopology B] [TopologicalSpace kˣ] (η : B →* kˣ) :
    Continuous η := continuous_of_discreteTopology

end PaperIII.Revised210

-- Replay the repaired arbitrary-dimensional matrix-continuity dependency.

-- Replay the explicit product-map continuity repair.
