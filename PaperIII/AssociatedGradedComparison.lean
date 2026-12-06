import PaperIII.RankTwoBrauerNesbitt
import PaperIII.ComparisonIntegration
/-! Rank-two characteristic-polynomial comparison for arbitrary
associated graded reductions, including characteristic two. -/
namespace PaperIII.AssociatedGradedComparison
open RankTwoSemisimplification
noncomputable section
variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

theorem det_add_one (f : Module.End k V) (hd : Module.finrank k V = 2) :
    (f+1).det = f.det + LinearMap.trace k V f + 1 := by
  rw [RankTwoBrauerNesbitt.det_add_rank_two hd,map_one,mul_one,LinearMap.trace_one,hd]
  push_cast
  ring

theorem graded_shifted_det (r : Representation k G V) (U : Subrepresentation r) (g : G) :
    (r g+1).det = (gradedRep r U g+1).det := by
  let P := U.toSubmodule
  have hP : P ≤ P.comap (r g+1) := by
    intro v hv
    change r g v + v ∈ P
    exact P.add_mem (U.apply_mem_toSubmodule g hv) hv
  rw [LinearMap.det_eq_det_mul_det P (r g+1) hP]
  have hR : (r g+1).restrict hP = U.toRepresentation g + 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl
  have hQ : P.mapQ P (r g+1) hP = quotientRep r U g+1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective P x
    simp [P,quotientRep,Module.End.one_eq_id]
  rw [hR,hQ]
  have he : gradedRep r U g+1 =
      (U.toRepresentation g+1).prodMap (quotientRep r U g+1) := by
    apply LinearMap.ext
    intro x
    rfl
  rw [he,LinearMap.det_prodMap]

theorem graded_trace (r : Representation k G V) (hd : Module.finrank k V = 2)
    (U : Subrepresentation r) (g : G) :
    r.character g = (gradedRep r U).character g := by
  have hdim : Module.finrank k (U.toSubmodule × (V ⧸ U.toSubmodule)) = 2 := by
    rw [Module.finrank_prod,U.toSubmodule.finrank_quotient_add_finrank] <;> first | exact hd | omega
  have h := graded_shifted_det r U g
  rw [det_add_one _ hd,det_add_one _ hdim,graded_det r U g] at h
  change LinearMap.trace k V (r g) =
    LinearMap.trace k (U.toSubmodule × (V ⧸ U.toSubmodule)) (gradedRep r U g)
  exact add_left_cancel (add_right_cancel h)

theorem semisimplification_trace (r : Representation k G V) (s : Representation k G W)
    (hd : Module.finrank k V = 2) (h : IsSemisimplification r s) (g : G) :
    r.character g = s.character g := by
  rcases h with ⟨_,e,he⟩ | ⟨U,_,_,e,he⟩
  · let E : Representation.Equiv r s := Representation.Equiv.mk e (fun g => by
      apply LinearMap.ext
      exact he g)
    exact congrFun (Representation.char_iso E) g
  · let E : Representation.Equiv (gradedRep r U) s := Representation.Equiv.mk e (fun g => by
      apply LinearMap.ext
      exact he g)
    exact (graded_trace r hd U g).trans (congrFun (Representation.char_iso E) g)

theorem arbitrary_semisimplification_comparison
    (r : Representation k G V) (s : Representation k G W)
    {X Y : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (rr : Representation k G X) (ss : Representation k G Y)
    [Representation.IsSemisimpleRepresentation rr] [Representation.IsSemisimpleRepresentation ss]
    (hdV : Module.finrank k V = 2) (hdW : Module.finrank k W = 2)
    (hdX : Module.finrank k X = 2) (hdY : Module.finrank k Y = 2)
    (hr : IsSemisimplification r rr) (hs : IsSemisimplification s ss)
    (ht : ∀ g, r.character g = s.character g)
    (hd : ∀ g, (r g).det = (s g).det) :
    Nonempty (Representation.Equiv rr ss) := by
  apply RankTwoBrauerNesbitt.rank_two_semisimple_iso rr ss hdX hdY
  · intro g
    rw [← semisimplification_trace r rr hdV hr g,← semisimplification_trace s ss hdW hs g]
    exact ht g
  · intro g
    rw [← semisimplification_det r rr hr g,← semisimplification_det s ss hs g]
    exact hd g

end
end PaperIII.AssociatedGradedComparison
