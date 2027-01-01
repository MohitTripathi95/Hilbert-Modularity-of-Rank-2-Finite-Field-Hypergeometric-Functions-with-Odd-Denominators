import PaperIII.RankTwoSemisimplification
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.Basic

/-! Shared Brauer–Nesbitt development. No inversion of the group order.
Use the actual group algebra, and Jacobson density on the product
of two semisimple modules with no off-diagonal homomorphisms.
The irreducible comparison works whenever the dimension is nonzero
in the coefficient field. Multiplicity comparison for arbitrary
semisimple modules remains a separate obligation. -/
namespace PaperIII.SharedBrauerNesbitt
open scoped MonoidAlgebra
noncomputable section

theorem group_algebra_trace {k G V W : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (r : Representation k G V) (s : Representation k G W)
    (h : ∀ g, r.character g = s.character g) (a : k[G]) :
    LinearMap.trace k V (r.asAlgebraHom a) =
      LinearMap.trace k W (s.asAlgebraHom a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single g c =>
    simp only [Representation.asAlgebraHom_single,map_smul]
    exact congrArg (fun t : k => c • t) (h g)

/-- Projection onto one orthogonal block commutes with every module
endomorphism, hence Jacobson density realizes it on a finite test set. -/
theorem density_projection {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSemisimpleModule R M] [IsSemisimpleModule R N]
    (hMN : ∀ f : M →ₗ[R] N, f = 0)
    (hNM : ∀ f : N →ₗ[R] M, f = 0)
    (S : Finset (M × N)) :
    ∃ a : R, ∀ x ∈ S, a • x = (x.1,0) := by
  let p : Module.End (Module.End R (M × N)) (M × N) :=
    { toFun := fun x => (x.1,0)
      map_add' := by intro x y; simp
      map_smul' := by
        intro f x
        have h₁ := hMN ((LinearMap.snd R M N).comp
          (f.comp (LinearMap.inl R M N)))
        have h₂ := hNM ((LinearMap.fst R M N).comp
          (f.comp (LinearMap.inr R M N)))
        have h₁' : (f (x.1,0)).2 = 0 :=
          DFunLike.congr_fun h₁ x.1
        have h₂' : (f (0,x.2)).1 = 0 :=
          DFunLike.congr_fun h₂ x.2
        have hx : f x = f (x.1,0) + f (0,x.2) := by
          rw [← map_add]
          congr 1
          exact Prod.ext (by simp) (by simp)
        change ((f x).1,0) = f (x.1,0)
        apply Prod.ext
        · rw [hx]
          change (f (x.1,0)).1 + (f (0,x.2)).1 = (f (x.1,0)).1
          rw [h₂',add_zero]
        · exact h₁'.symm }
  let U : Submodule R (M × N) := LinearMap.range (LinearMap.inl R M N)
  let T : Submodule R (M × N) := LinearMap.range (LinearMap.inr R M N)
  have hU : IsSemisimpleModule R U := IsSemisimpleModule.range _
  have hT : IsSemisimpleModule R T := IsSemisimpleModule.range _
  have htop : U ⊔ T = ⊤ := by
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨(x.1,0), ?_, (0,x.2), ?_, ?_⟩
    · exact ⟨x.1,rfl⟩
    · exact ⟨x.2,rfl⟩
    · exact Prod.ext (by simp) (by simp)
  have hsum := IsSemisimpleModule.sup hU hT
  rw [htop] at hsum
  letI : IsSemisimpleModule R (↥(⊤ : Submodule R (M × N))) := hsum
  letI : IsSemisimpleModule R (M × N) :=
    IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := M × N)).symm
  obtain ⟨a,ha⟩ := jacobson_density p S
  exact ⟨a,fun x hx => (ha x hx).symm⟩

theorem orthogonal_trace_impossible {k G V W : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (r : Representation k G V) (s : Representation k G W)
    [IsSemisimpleModule k[G] r.asModule] [IsSemisimpleModule k[G] s.asModule]
    (hMN : ∀ f : r.asModule →ₗ[k[G]] s.asModule, f = 0)
    (hNM : ∀ f : s.asModule →ₗ[k[G]] r.asModule, f = 0)
    (hd : (Module.finrank k V : k) ≠ 0)
    (ht : ∀ g, r.character g = s.character g) : False := by
  classical
  let b := Module.Free.chooseBasis k V
  let c := Module.Free.chooseBasis k W
  let S₁ : Finset (r.asModule × s.asModule) :=
    Finset.univ.image (fun i => (r.asModuleEquiv.symm (b i),0))
  let S₂ : Finset (r.asModule × s.asModule) :=
    Finset.univ.image (fun i => (0,s.asModuleEquiv.symm (c i)))
  obtain ⟨a,ha⟩ := density_projection hMN hNM (S₁ ∪ S₂)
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
  have h := group_algebra_trace r s ht a
  rw [hr,hs,LinearMap.trace_one,map_zero] at h
  exact hd h

theorem irreducible_trace_iso {k G V W : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (r : Representation k G V) (s : Representation k G W)
    [Representation.IsIrreducible r] [Representation.IsIrreducible s]
    (hd : (Module.finrank k V : k) ≠ 0)
    (ht : ∀ g, r.character g = s.character g) :
    Nonempty (Representation.Equiv r s) := by
  by_contra h
  have hMN (f : r.asModule →ₗ[k[G]] s.asModule) : f = 0 := by
    rcases LinearMap.bijective_or_eq_zero f with hf | hf
    · let I := (Representation.IntertwiningMap.equivLinearMapAsModule r s).symm f
      have hI : Function.Bijective I := hf
      exact False.elim (h ⟨I.ofBijective hI⟩)
    · exact hf
  have hNM (f : s.asModule →ₗ[k[G]] r.asModule) : f = 0 := by
    rcases LinearMap.bijective_or_eq_zero f with hf | hf
    · let I := (Representation.IntertwiningMap.equivLinearMapAsModule s r).symm f
      have hI : Function.Bijective I := hf
      exact False.elim (h ⟨(I.ofBijective hI).symm⟩)
    · exact hf
  exact orthogonal_trace_impossible r s hMN hNM hd ht

end
end PaperIII.SharedBrauerNesbitt
