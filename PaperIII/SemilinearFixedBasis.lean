import PaperIII.FiniteTraceDescent
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Actual semilinear fixed-basis theorem. For a finite Galois extension,
the fixed vectors of a normalized semilinear Galois action span the
extension vector space. Dedekind independence replaces averaging by
the group order, which might vanish in the coefficient field. -/
namespace PaperIII.SemilinearFixedBasis
noncomputable section
universe uV
variable {K L : Type*} {V : Type uV} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [AddCommGroup V] [Module L V]

structure Action where
  act : (L ≃ₐ[K] L) → V →+ V
  one_act : ∀ v, act 1 v = v
  mul_act : ∀ g h v, act (g*h) v = act g (act h v)
  smul_act : ∀ g (c : L) v, act g (c • v) = g c • act g v

def fixed (A : Action (K := K) (L := L) (V := V)) : Set V :=
  {v | ∀ g, A.act g v = v}

theorem automorphisms_independent :
    LinearIndependent L (fun g : L ≃ₐ[K] L => (g : L → L)) :=
  LinearIndependent.comp (ι' := L ≃ₐ[K] L)
    (linearIndependent_monoidHom L L) (fun f => f)
    (fun x y h => by ext; exact DFunLike.ext_iff.1 h _)

theorem sum_fixed (A : Action (K := K) (L := L) (V := V)) (v : V) :
    (∑ g : L ≃ₐ[K] L, A.act g v) ∈ fixed A := by
  classical
  intro h
  rw [map_sum]
  simp_rw [← A.mul_act]
  exact (Fintype.sum_bijective (fun i : L ≃ₐ[K] L => h*i)
    (Group.mulLeft_bijective h) _ _ (fun i => rfl))

theorem fixed_span_top (A : Action (K := K) (L := L) (V := V)) :
    Submodule.span L (fixed A) = ⊤ := by
  classical
  apply top_unique
  intro v _
  by_contra hv
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hz (c : L) : ∑ g : L ≃ₐ[K] L, g c * f (A.act g v) = 0 := by
    have hm := hker (Submodule.subset_span (sum_fixed A (c • v)))
    change f (∑ g : L ≃ₐ[K] L, A.act g (c • v)) = 0 at hm
    simpa only [map_sum,A.smul_act,map_smul,smul_eq_mul] using hm
  have he : (∑ g : L ≃ₐ[K] L, f (A.act g v) • (g : L → L)) = 0 := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using hz c
  have hi := (Fintype.linearIndependent_iff.mp
    (automorphisms_independent (K := K) (L := L))) _ he 1
  rw [A.one_act] at hi
  exact hf hi

theorem exists_fixed_basis (A : Action (K := K) (L := L) (V := V)) :
    ∃ (ι : Type uV) (b : Module.Basis ι L V), ∀ i g, A.act g (b i) = b i := by
  classical
  have h : ⊤ ≤ Submodule.span L (fixed A) := (fixed_span_top A).ge
  refine ⟨_, Module.Basis.ofSpan h, ?_⟩
  intro i g
  exact (Module.Basis.ofSpan_subset h ⟨i,rfl⟩) g

theorem fixed_basis_coordinates (A : Action (K := K) (L := L) (V := V))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι L V)
    (hb : ∀ i g, A.act g (b i) = b i) (v : V) (hv : v ∈ fixed A) (i : ι) :
    ∃ c : K, algebraMap K L c = b.repr v i := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed (b.repr v i)).2
  intro g
  have he : (∑ j : ι, g (b.repr v j) • b j) = v := by
    have hh := congrArg (A.act g) (b.sum_repr v)
    rw [map_sum,hv g] at hh
    simpa only [A.smul_act,hb] using hh
  have hi := congrArg (fun w => b.repr w i) he
  change (b.repr (∑ j : ι, g (b.repr v j) • b j)) i = b.repr v i at hi
  rw [map_sum, Finsupp.finsetSum_apply] at hi
  calc
    g (b.repr v i) = (b.repr (g (b.repr v i) • b i)) i := by
      simp [b.repr_self]
    _ = ∑ j : ι, (b.repr (g (b.repr v j) • b j)) i := by
      symm
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [b.repr_self, Finsupp.single_apply, hj, Ne.symm hj]
      · simp
    _ = b.repr v i := hi

end
end PaperIII.SemilinearFixedBasis
