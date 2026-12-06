import PaperIII.SharedBrauerNesbitt
import Mathlib

/-! Rank-two determinant comparison in every characteristic.
In characteristic two trace alone cannot detect a doubled constituent.
The determinant identity extends the full characteristic polynomial
data to the group algebra, then Jacobson density detects disjoint
semisimple blocks without dividing by the dimension. -/
namespace PaperIII.RankTwoBrauerNesbitt
open scoped MonoidAlgebra
noncomputable section
variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

theorem det_add_rank_two (hd : Module.finrank k V = 2)
    (A B : Module.End k V) :
    (A+B).det = A.det+B.det+LinearMap.trace k V A*LinearMap.trace k V B-
      LinearMap.trace k V (A*B) := by
  let b : Module.Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hd
  simp only [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace k b]
  change (LinearMap.toMatrix b b (A+B)).det = _
  simp only [map_add, LinearMap.toMatrix_mul, Matrix.det_fin_two,
    Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem group_algebra_det (r : Representation k G V) (s : Representation k G W)
    (hdV : Module.finrank k V = 2) (hdW : Module.finrank k W = 2)
    (ht : ∀ g, r.character g = s.character g)
    (hd : ∀ g, (r g).det = (s g).det) (a : k[G]) :
    (r.asAlgebraHom a).det = (s.asAlgebraHom a).det := by
  have htr := SharedBrauerNesbitt.group_algebra_trace r s ht
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [hdV,hdW]
  | add a b ha hb =>
    rw [map_add r.asAlgebraHom a b, map_add s.asAlgebraHom a b,
      det_add_rank_two hdV, det_add_rank_two hdW, ha, hb, htr a, htr b,
      ← map_mul r.asAlgebraHom a b, ← map_mul s.asAlgebraHom a b, htr (a*b)]
  | single g c =>
    simp only [Representation.asAlgebraHom_single,LinearMap.det_smul,hdV,hdW,hd g]

theorem orthogonal_det_impossible {k G V W : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (r : Representation k G V) (s : Representation k G W)
    [IsSemisimpleModule k[G] r.asModule] [IsSemisimpleModule k[G] s.asModule]
    (hMN : ∀ f : r.asModule →ₗ[k[G]] s.asModule, f = 0)
    (hNM : ∀ f : s.asModule →ₗ[k[G]] r.asModule, f = 0)
    (hdV : Module.finrank k V = 2) (hdW : Module.finrank k W = 2)
    (ht : ∀ g, r.character g = s.character g)
    (hdet : ∀ g, (r g).det = (s g).det) : False := by
  classical
  let b := Module.Free.chooseBasis k V
  let c := Module.Free.chooseBasis k W
  let S₁ : Finset (r.asModule × s.asModule) :=
    Finset.univ.image (fun i => (r.asModuleEquiv.symm (b i),0))
  let S₂ : Finset (r.asModule × s.asModule) :=
    Finset.univ.image (fun i => (0,s.asModuleEquiv.symm (c i)))
  obtain ⟨a,ha⟩ := SharedBrauerNesbitt.density_projection hMN hNM (S₁ ∪ S₂)
  have hr : r.asAlgebraHom a = 1 := by
    apply b.ext
    intro i
    have hm : (r.asModuleEquiv.symm (b i),0) ∈ S₁ ∪ S₂ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have h := congrArg Prod.fst (ha _ hm)
    change r.asAlgebraHom a (b i) = b i at h
    exact h
  have hs : s.asAlgebraHom a = 0 := by
    apply c.ext
    intro i
    have hm : (0,s.asModuleEquiv.symm (c i)) ∈ S₁ ∪ S₂ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have h := congrArg Prod.snd (ha _ hm)
    change s.asAlgebraHom a (c i) = 0 at h
    exact h
  have h := group_algebra_det r s hdV hdW ht hdet a
  rw [hr,hs,map_one,LinearMap.det_zero,hdW] at h
  norm_num at h



theorem iso_if_source_irreducible (r : Representation k G V) (s : Representation k G W)
    [Representation.IsIrreducible r] [IsSemisimpleModule k[G] s.asModule]
    (hdV : Module.finrank k V = 2) (hdW : Module.finrank k W = 2)
    (ht : ∀ g, r.character g = s.character g)
    (hd : ∀ g, (r g).det = (s g).det) :
    Nonempty (Representation.Equiv r s) := by
  by_contra h
  have hdim : Module.finrank k V = Module.finrank k W := hdV.trans hdW.symm
  have hMN (f : r.asModule →ₗ[k[G]] s.asModule) : f = 0 := by
    let I := (Representation.IntertwiningMap.equivLinearMapAsModule r s).symm f
    rcases Representation.IsIrreducible.injective_or_eq_zero I with hi | hz
    · have hs : Function.Surjective I :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
          (f := I.toLinearMap)).mp hi
      exact False.elim (h ⟨I.ofBijective ⟨hi,hs⟩⟩)
    · simpa [I] using congrArg (Representation.IntertwiningMap.equivLinearMapAsModule r s) hz
  have hNM (f : s.asModule →ₗ[k[G]] r.asModule) : f = 0 := by
    let I := (Representation.IntertwiningMap.equivLinearMapAsModule s r).symm f
    rcases Representation.IsIrreducible.surjective_or_eq_zero I with hs | hz
    · have hi : Function.Injective I :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm
          (f := I.toLinearMap)).mpr hs
      exact False.elim (h ⟨(I.ofBijective ⟨hi,hs⟩).symm⟩)
    · simpa [I] using congrArg (Representation.IntertwiningMap.equivLinearMapAsModule s r) hz
  exact orthogonal_det_impossible r s hMN hNM hdV hdW ht hd

/-- One-dimensional representations act by their trace, without a
choice of normalization of the eigenvector. -/
theorem line_action (r : Representation k G V) (hd : Module.finrank k V = 1) (g : G) :
    r g = r.character g • LinearMap.id := by
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (r g)
  have ht : r.character g = c := by
    change LinearMap.trace k V (r g) = c
    rw [hc,map_smul,LinearMap.trace_id,hd]
    simp
  rw [ht]
  exact hc

def lineCharacter (r : Representation k G V) (hd : Module.finrank k V = 1) : G →* k where
  toFun := r.character
  map_one' := by rw [Representation.char_one,hd]; simp
  map_mul' g h := by
    change LinearMap.trace k V (r (g*h)) = r.character g * r.character h
    rw [map_mul,line_action r hd g,line_action r hd h]
    have hid : (LinearMap.id : Module.End k V) * LinearMap.id = LinearMap.id := by
      change (1 : Module.End k V) * 1 = 1
      exact one_mul 1
    simp [hid,LinearMap.trace_id,hd,smul_mul_assoc,mul_smul_comm,mul_comm]

def pairRep (a b : G →* k) : Representation k G (k × k) where
  toFun g := (a g • (LinearMap.id : k →ₗ[k] k)).prodMap (b g • LinearMap.id)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [map_mul,Module.End.mul_apply,mul_assoc]

theorem pairRep_trace (a b : G →* k) (g : G) :
    (pairRep a b).character g = a g + b g := by
  change LinearMap.trace k (k × k) ((a g • (LinearMap.id : k →ₗ[k] k)).prodMap (b g • LinearMap.id)) = _
  rw [LinearMap.trace_prodMap']
  simp

theorem pairRep_det (a b : G →* k) (g : G) :
    (pairRep a b g).det = a g * b g := by
  change ((a g • (LinearMap.id : k →ₗ[k] k)).prodMap
    (b g • (LinearMap.id : k →ₗ[k] k))).det = _
  rw [LinearMap.det_prodMap]
  simp

theorem split_from_complement (r : Representation k G V) (hd : Module.finrank k V = 2)
    (U T : Subrepresentation r) (hc : IsCompl U T)
    (hU0 : U ≠ ⊥) (hU1 : U ≠ ⊤) (hT0 : T ≠ ⊥) (hT1 : T ≠ ⊤) :
    ∃ a b : G →* k, Nonempty (Representation.Equiv (pairRep a b) r) := by
  have hu := (RankTwoSemisimplification.proper_subrep_dims r hd U hU0 hU1).1
  have ht := (RankTwoSemisimplification.proper_subrep_dims r hd T hT0 hT1).1
  have hc' : IsCompl U.toSubmodule T.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hc.1)
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hc.2)
  let eU := (Module.nonempty_linearEquiv_of_finrank_eq_one hu).some
  let eT := (Module.nonempty_linearEquiv_of_finrank_eq_one ht).some
  let e := (eU.prodCongr eT).trans (Submodule.prodEquivOfIsCompl U.toSubmodule T.toSubmodule hc')
  let a := lineCharacter U.toRepresentation hu
  let b := lineCharacter T.toRepresentation ht
  refine ⟨a,b,⟨Representation.Equiv.mk e ?_⟩⟩
  intro g
  apply LinearMap.ext
  intro x
  change e ((pairRep a b g) x) = r g (e x)
  change (↑(eU (a g * x.1)) : V) + ↑(eT (b g * x.2)) =
      r g ((↑(eU x.1) : V) + ↑(eT x.2))
  rw [map_add]
  have h1 := DFunLike.congr_fun (line_action U.toRepresentation hu g) (eU x.1)
  have h2 := DFunLike.congr_fun (line_action T.toRepresentation ht g) (eT x.2)
  change (U.toRepresentation g) (eU x.1) = a g • eU x.1 at h1
  change (T.toRepresentation g) (eT x.2) = b g • eT x.2 at h2
  have h1' := congrArg Subtype.val h1
  have h2' := congrArg Subtype.val h2
  change r g (↑(eU x.1)) = a g • (↑(eU x.1) : V) at h1'
  change r g (↑(eT x.2)) = b g • (↑(eT x.2) : V) at h2'
  rw [h1',h2']
  simp only [← smul_eq_mul, map_smul, Submodule.coe_smul]

theorem split_of_semisimple_reducible (r : Representation k G V)
    (hd : Module.finrank k V = 2) [Representation.IsSemisimpleRepresentation r]
    (hir : ¬ Representation.IsIrreducible r) :
    ∃ a b : G →* k, Nonempty (Representation.Equiv (pairRep a b) r) := by
  classical
  have hbt : (⊥ : Subrepresentation r) ≠ ⊤ := by
    intro h
    have h' := congrArg (fun U : Subrepresentation r => Module.finrank k U.toSubmodule) h
    change Module.finrank k (⊥ : Submodule k V) = Module.finrank k (⊤ : Submodule k V) at h'
    simp [hd] at h'
  letI : Nontrivial (Subrepresentation r) := ⟨⟨⊥,⊤,hbt⟩⟩
  have hproper : ∃ U : Subrepresentation r, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra! h
    exact hir ⟨fun U => or_iff_not_imp_left.mpr (h U)⟩
  obtain ⟨U,hU0,hU1⟩ := hproper
  obtain ⟨T,hc⟩ := exists_isCompl U
  have hT0 : T ≠ ⊥ := by
    intro h
    apply hU1
    simpa [h] using codisjoint_iff.mp hc.2
  have hT1 : T ≠ ⊤ := by
    intro h
    apply hU0
    simpa [h] using disjoint_iff.mp hc.1
  exact split_from_complement r hd U T hc hU0 hU1 hT0 hT1

theorem monoid_field_value_ne_zero (a : G →* k) (g : G) : a g ≠ 0 := by
  intro h
  have he : a g * a g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [h,zero_mul] at he
  exact zero_ne_one he

/-- If two unordered pairs of scalar characters agree pointwise,
then their characters agree globally up to one fixed permutation.
This also handles repeated characters in characteristic two. -/
theorem match_scalar_characters (a b c d : G →* k)
    (ht : ∀ g, a g + b g = c g + d g)
    (hd : ∀ g, a g * b g = c g * d g) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hroot (g : G) : a g = c g ∨ a g = d g := by
    have hz : (a g-c g)*(a g-d g) = 0 := by
      calc
        _ = a g*(a g-(c g+d g))+c g*d g := by ring
        _ = 0 := by rw [← ht g,← hd g]; ring
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  by_cases hac : a = c
  · left
    refine ⟨hac,?_⟩
    ext g
    exact add_left_cancel (by simpa only [hac] using ht g)
  · obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hac
    have hx' := (hroot x).resolve_left hx
    have had : a = d := by
      ext y
      by_contra hy
      have hy' := (hroot y).resolve_right hy
      rcases hroot (x*y) with h | h
      · simp only [map_mul,hy'] at h
        exact hx (mul_right_cancel₀ (monoid_field_value_ne_zero c y) h)
      · simp only [map_mul,hx'] at h
        exact hy (mul_left_cancel₀ (monoid_field_value_ne_zero d x) h)
    right
    refine ⟨had,?_⟩
    ext g
    have h := ht g
    rw [had,add_comm (c g) (d g)] at h
    exact add_left_cancel h

theorem pair_iso (a b c d : G →* k)
    (h : (a=c ∧ b=d) ∨ (a=d ∧ b=c)) :
    Nonempty (Representation.Equiv (pairRep a b) (pairRep c d)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Representation.Equiv.mk (LinearEquiv.refl k _) (by intro g; simp)⟩
  · refine ⟨Representation.Equiv.mk (LinearEquiv.prodComm k k k) ?_⟩
    intro g
    ext x <;> rfl

theorem rank_two_semisimple_iso (r : Representation k G V) (s : Representation k G W)
    [Representation.IsSemisimpleRepresentation r] [Representation.IsSemisimpleRepresentation s]
    (hdV : Module.finrank k V = 2) (hdW : Module.finrank k W = 2)
    (ht : ∀ g, r.character g = s.character g)
    (hd : ∀ g, (r g).det = (s g).det) :
    Nonempty (Representation.Equiv r s) := by
  classical
  letI : IsSemisimpleModule k[G] r.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule r).mp inferInstance
  letI : IsSemisimpleModule k[G] s.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule s).mp inferInstance
  by_cases hr : Representation.IsIrreducible r
  · exact iso_if_source_irreducible r s hdV hdW ht hd
  by_cases hs : Representation.IsIrreducible s
  · obtain ⟨e⟩ := iso_if_source_irreducible s r hdW hdV (fun g => (ht g).symm) (fun g => (hd g).symm)
    exact ⟨e.symm⟩
  obtain ⟨a,b,⟨e⟩⟩ := split_of_semisimple_reducible r hdV hr
  obtain ⟨c,d,⟨f⟩⟩ := split_of_semisimple_reducible s hdW hs
  have ht' (g : G) : a g+b g = c g+d g := by
    rw [← pairRep_trace a b g,← pairRep_trace c d g,Representation.char_iso e,Representation.char_iso f]
    exact ht g
  have hd' (g : G) : a g*b g = c g*d g := by
    rw [← pairRep_det a b g,← pairRep_det c d g]
    rw [RankTwoSemisimplification.intertwines_det _ _ e.toLinearEquiv e.toIntertwiningMap.isIntertwining g,
        RankTwoSemisimplification.intertwines_det _ _ f.toLinearEquiv f.toIntertwiningMap.isIntertwining g]
    exact hd g
  obtain ⟨j⟩ := pair_iso a b c d (match_scalar_characters a b c d ht' hd')
  exact ⟨(e.symm.trans j).trans f⟩

end
end PaperIII.RankTwoBrauerNesbitt
