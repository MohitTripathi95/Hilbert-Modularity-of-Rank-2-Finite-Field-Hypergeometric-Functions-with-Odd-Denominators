import PaperIII.Manuscript20And22Comparison
import Mathlib.Algebra.Module.Lattice
import Mathlib.RepresentationTheory.Semisimple

/-! Complete the linear-algebra prerequisites of Lemma 20, using
Mathlib's existing lattice basis extension and the verified rank-two
associated graded comparison. No new Brauer–Nesbitt argument. -/
namespace PaperIII.Manuscript20LatticeCompletion
open RankTwoSemisimplification StableLatticeAssembly
open scoped MonoidAlgebra
noncomputable section

section Lattice
variable {R E : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E] [Module.IsTorsionFree R E]

def integralBasis (M : Submodule R (Fin 2 → E)) [Submodule.IsSpanningLattice E M] :
    Module.Basis (Fin 2) R M :=
  haveI : Module.Finite R M := Submodule.IsLattice.finite E M
  haveI : Module.Free R M := Submodule.IsLattice.free E M
  Module.finBasisOfFinrankEq R M (by
    rw [Submodule.IsFullLattice.finrank_eq E M]
    simp)

def rationalBasis (M : Submodule R (Fin 2 → E)) [Submodule.IsSpanningLattice E M] :
    Module.Basis (Fin 2) E (Fin 2 → E) :=
  (integralBasis M).extendOfIsFullLattice E

theorem rationalBasis_value (M : Submodule R (Fin 2 → E))
    [Submodule.IsSpanningLattice E M] (i : Fin 2) :
    rationalBasis M i = (integralBasis M i : Fin 2 → E) :=
  Module.Basis.extendOfIsFullLattice_apply E (integralBasis M) i

variable {G : Type*} [Group G]
    (r : Representation E G (Fin 2 → E))
    (M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) r))
    [Submodule.IsSpanningLattice E M.toSubmodule]

def stableIntegralMatrix : G →* Matrix (Fin 2) (Fin 2) R :=
  stableSubmoduleMatrix (ArchiveCoefficientLattices.restrictRep (R := R) r)
    M (integralBasis M.toSubmodule)

theorem stableIntegralMatrix_realizes (g : G) :
    (stableIntegralMatrix r M g).map (algebraMap R E) =
      LinearMap.toMatrix (rationalBasis M.toSubmodule) (rationalBasis M.toSubmodule) (r g) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,stableIntegralMatrix,stable_submodule_matrix_entry,
    LinearMap.toMatrix_apply]
  let b := integralBasis M.toSubmodule
  let c := rationalBasis M.toSubmodule
  have hsum := b.sum_repr (M.toRepresentation g (b j))
  have h : (∑ l : Fin 2, (algebraMap R E (b.repr (M.toRepresentation g (b j)) l)) • c l) =
      r g (c j) := by
    calc
      _ = ∑ l : Fin 2, b.repr (M.toRepresentation g (b j)) l •
          (b l : Fin 2 → E) := by
        apply Finset.sum_congr rfl
        intro l _
        change (algebraMap R E (b.repr (M.toRepresentation g (b j)) l)) •
          rationalBasis M.toSubmodule l = _
        rw [rationalBasis_value, IsScalarTower.algebraMap_smul] <;> rfl
      _ = (M.toRepresentation g (b j) : Fin 2 → E) := by
        have hh := congrArg (fun x : M.toSubmodule => (x : Fin 2 → E)) hsum
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using hh
      _ = r g (c j) := by
        change r g (b j : Fin 2 → E) = r g (rationalBasis M.toSubmodule j)
        rw [rationalBasis_value] <;> rfl
  change algebraMap R E (b.repr (M.toRepresentation g (b j)) i) =
    c.repr (r g (c j)) i
  rw [← h, Module.Basis.repr_sum_self]

end Lattice

section Semisimple
variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem line_irreducible [FiniteDimensional k V] (r : Representation k G V)
    (h : Module.finrank k V = 1) : Representation.IsIrreducible r := by
  have hbt : (⊥ : Subrepresentation r) ≠ ⊤ := by
    intro he
    have he' := congrArg (fun U : Subrepresentation r => Module.finrank k U.toSubmodule) he
    change Module.finrank k (⊥ : Submodule k V) = Module.finrank k (⊤ : Submodule k V) at he'
    simp [h] at he'
  letI : Nontrivial (Subrepresentation r) := ⟨⟨⊥,⊤,hbt⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro U hu
  by_contra ht
  have hbot : U.toSubmodule ≠ ⊥ := fun he => hu (Subrepresentation.toSubmodule_injective he)
  have htop : U.toSubmodule ≠ ⊤ := fun he => ht (Subrepresentation.toSubmodule_injective he)
  have h0 : Module.finrank k U.toSubmodule ≠ 0 := fun he => hbot (Submodule.finrank_eq_zero.mp he)
  have hl := Submodule.finrank_lt htop
  omega

theorem product_of_irreducibles_semisimple
    (r : Representation k G V) (s : Representation k G W)
    [Representation.IsIrreducible r] [Representation.IsIrreducible s] :
    Representation.IsSemisimpleRepresentation (r.prod s) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let f := Representation.IntertwiningMap.equivLinearMapAsModule r (r.prod s)
    (Representation.IntertwiningMap.inl k r s)
  let g := Representation.IntertwiningMap.equivLinearMapAsModule s (r.prod s)
    (Representation.IntertwiningMap.inr k r s)
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst h
  have hg : Function.Injective g := by
    intro a b h
    exact congrArg Prod.snd h
  let ef : r.asModule ≃ₗ[k[G]] f.range :=
    LinearEquiv.ofBijective f.rangeRestrict
      ⟨fun a b h => hf (congrArg Subtype.val h),fun ⟨x,hx⟩ => by
        obtain ⟨y,hy⟩ := hx
        exact ⟨y,Subtype.ext hy⟩⟩
  let eg : s.asModule ≃ₗ[k[G]] g.range :=
    LinearEquiv.ofBijective g.rangeRestrict
      ⟨fun a b h => hg (congrArg Subtype.val h),fun ⟨x,hx⟩ => by
        obtain ⟨y,hy⟩ := hx
        exact ⟨y,Subtype.ext hy⟩⟩
  have hfs : IsSimpleModule k[G] f.range := (LinearEquiv.isSimpleModule_iff ef).mp inferInstance
  have hgs : IsSimpleModule k[G] g.range := (LinearEquiv.isSimpleModule_iff eg).mp inferInstance
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  apply top_unique
  intro x _
  let S : Set (Submodule k[G] (r.prod s).asModule) :=
    {m | IsSimpleModule k[G] m}
  have hfle : f.range ≤ sSup S := le_sSup (show f.range ∈ S from hfs)
  have hgle : g.range ≤ sSup S := le_sSup (show g.range ∈ S from hgs)
  have h1 : f x.1 ∈ sSup S := hfle ⟨x.1,rfl⟩
  have h2 : g x.2 ∈ sSup S := hgle ⟨x.2,rfl⟩
  have h := Submodule.add_mem (sSup S) h1 h2
  have he : (f x.1 + g x.2 : (r.prod s).asModule) = x := by
    change ((x.1, (0 : W)) : V × W) + (0,x.2) = x
    exact Prod.ext (add_zero _) (zero_add _)
  exact (congrArg (fun y : (r.prod s).asModule => y ∈ sSup S) he).mp h

/-- Conjugate a representation by an actual vector-space isomorphism. -/
def transport (r : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W where
  toFun g := e.toLinearMap.comp ((r g).comp e.symm.toLinearMap)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [map_mul,Module.End.mul_apply]

theorem transport_intertwines (r : Representation k G V) (e : V ≃ₗ[k] W) :
    Intertwines r (transport r e) e := by
  intro g v
  simp [transport]

theorem transport_semisimple (r : Representation k G V) (e : V ≃ₗ[k] W)
    [Representation.IsSemisimpleRepresentation r] :
    Representation.IsSemisimpleRepresentation (transport r e) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let h : Representation.Equiv r (transport r e) :=
    Representation.Equiv.mk e (fun g => LinearMap.ext (transport_intertwines r e g))
  let f := Representation.IntertwiningMap.equivLinearMapAsModule r (transport r e)
    h.toIntertwiningMap
  have hf : Function.Bijective f := e.bijective
  letI : IsSemisimpleModule k[G] r.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule r).mp inferInstance
  exact IsSemisimpleModule.of_surjective f hf.2

theorem rank_two_semisimplification_exists [FiniteDimensional k V]
    (r : Representation k G V) (hd : Module.finrank k V = 2) :
    ∃ s : Representation k G V,
      IsSemisimplification r s ∧ Representation.IsSemisimpleRepresentation s := by
  classical
  by_cases hi : Representation.IsIrreducible r
  · letI := hi
    refine ⟨r,Or.inl ⟨hi,LinearEquiv.refl k V,?_⟩,?_⟩
    · intro g v; rfl
    · rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
      infer_instance
  · have hbt : (⊥ : Subrepresentation r) ≠ ⊤ := by
      intro he
      have he' := congrArg (fun U : Subrepresentation r => Module.finrank k U.toSubmodule) he
      change Module.finrank k (⊥ : Submodule k V) = Module.finrank k (⊤ : Submodule k V) at he'
      simp [hd] at he'
    letI : Nontrivial (Subrepresentation r) := ⟨⟨⊥,⊤,hbt⟩⟩
    have hp : ∃ U : Subrepresentation r, U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! h
      exact hi ⟨fun U => or_iff_not_imp_left.mpr (h U)⟩
    obtain ⟨U,h0,h1⟩ := hp
    obtain ⟨hu,hq⟩ := proper_subrep_dims r hd U h0 h1
    letI := line_irreducible U.toRepresentation hu
    letI := line_irreducible (quotientRep r U) hq
    letI : Representation.IsSemisimpleRepresentation (gradedRep r U) :=
      product_of_irreducibles_semisimple _ _
    let e : (U.toSubmodule × (V ⧸ U.toSubmodule)) ≃ₗ[k] V :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,hu,hq,hd])
    exact ⟨transport (gradedRep r U) e,
      Or.inr ⟨U,hu,hq,e,transport_intertwines _ _⟩,transport_semisimple _ _⟩

def matrixOfRep (r : Representation k G (Fin 2 → k)) :
    G →* Matrix (Fin 2) (Fin 2) k where
  toFun g := LinearMap.toMatrix' (r g)
  map_one' := by rw [map_one,LinearMap.toMatrix'_one]
  map_mul' g h := by rw [map_mul,LinearMap.toMatrix'_mul]

theorem matrixOfRep_recovers (r : Representation k G (Fin 2 → k)) :
    FinalOddness.matrixRep (matrixOfRep r) = r := by
  apply MonoidHom.ext
  intro g
  exact Matrix.toLin'_toMatrix' (r g)

theorem residual_matrix_semisimplification_exists
    (r : G →* Matrix (Fin 2) (Fin 2) k) :
    ∃ s : G →* Matrix (Fin 2) (Fin 2) k,
      IsSemisimplification (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s) := by
  obtain ⟨s,hs,hss⟩ := rank_two_semisimplification_exists (FinalOddness.matrixRep r) (by simp)
  exact ⟨matrixOfRep s,by rw [matrixOfRep_recovers]; exact hs,
    by rw [matrixOfRep_recovers]; exact hss⟩


/-- Existence of isomorphic semisimplifications in the common residual
coefficient field; the comparison is the previously verified theorem,
not a new trace or determinant argument. -/
theorem common_valuation_semisimplifications_exist
    {F H E : Type*} [Field F] [Field H] [Field E]
    (A : ValuationSubring E) (i : F →+* E) (j : H →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i))
    (s : G →* Matrix (Fin 2) (Fin 2) (A.comap j))
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A i) r)))
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A j) s)))) :
    ∃ rr ss : G →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A),
      IsSemisimplification (FinalOddness.matrixRep
        (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
          (integralScalarExtension (valuationRingEmbedding A i) r)))
        (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep
        (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
          (integralScalarExtension (valuationRingEmbedding A j) s)))
        (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  obtain ⟨rr,hr,hrss⟩ := residual_matrix_semisimplification_exists
    (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
      (integralScalarExtension (valuationRingEmbedding A i) r))
  obtain ⟨ss,hs,hsss⟩ := residual_matrix_semisimplification_exists
    (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
      (integralScalarExtension (valuationRingEmbedding A j) s))
  letI := hrss
  letI := hsss
  exact ⟨rr,ss,hr,hs,hrss,hsss,
    Manuscript20And22Comparison.common_valuation_comparison_of_equiv A i j r s e rr ss hr hs⟩

/-- The same comparison for a specialization, using the exact reduction
under restriction already proved in Manuscript20And22Comparison.
The section map must be the actual geometric fibre map when applied to
a lisse sheaf; this theorem does not construct that geometric map. -/
theorem specialized_valuation_semisimplifications_exist
    {H₀ F H E : Type*} [Group H₀] [Field F] [Field H] [Field E]
    (sectionMap : H₀ →* G) (A : ValuationSubring E)
    (i : F →+* E) (j : H →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i))
    (s : H₀ →* Matrix (Fin 2) (Fin 2) (A.comap j))
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A i) (r.comp sectionMap))))
      (FinalOddness.matrixRep (integralScalarExtension A.subtype
        (integralScalarExtension (valuationRingEmbedding A j) s)))) :
    ∃ rr ss : H₀ →* Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A),
      IsSemisimplification (FinalOddness.matrixRep
        (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
          (integralScalarExtension (valuationRingEmbedding A i) (r.comp sectionMap))))
        (FinalOddness.matrixRep rr) ∧
      IsSemisimplification (FinalOddness.matrixRep
        (Manuscript38.reductionRepresentation (IsLocalRing.residue A)
          (integralScalarExtension (valuationRingEmbedding A j) s)))
        (FinalOddness.matrixRep ss) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr) ∧
      Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss) ∧
      Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  common_valuation_semisimplifications_exist A i j (r.comp sectionMap) s e

end Semisimple
end
end PaperIII.Manuscript20LatticeCompletion
