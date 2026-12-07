import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import PaperIII.AssociatedGradedComparison
import PaperIII.IntegralLatticeComparison
/-! The common integral matrix model and arbitrary associated-graded
comparison are combined without assuming either reduction semisimple.
A basis of each stable lattice supplies the integral matrices; actual
local coefficient-ring construction remains a separate obligation. -/
namespace PaperIII.StableLatticeAssembly
open Matrix RankTwoSemisimplification
noncomputable section
variable {R L k G : Type*} [CommRing R] [Field L] [Field k] [Group G]

theorem stable_lattice_semisimplifications
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  have hp := IntegralLatticeComparison.common_lattice_reduction_charpoly inc hi red r s P hP h
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r))
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s))
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr hs
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r g).map red).trace = ((s g).map red).trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    change ((r g).map red).det = ((s g).map red).det
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using hh

theorem comparison_after_coefficient_enlargement {R' k' : Type*} [CommRing R'] [Field k']
    (inc : R →+* L) (hi : Function.Injective inc) (j : R →+* R') (red : R' →+* k')
    (r s : G →* Matrix (Fin 2) (Fin 2) R) (P : Matrix (Fin 2) (Fin 2) L)
    (hP : IsUnit P.det) (h : ∀ g, (r g).map inc = P*(s g).map inc*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k')
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j) r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j) s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  stable_lattice_semisimplifications inc hi (red.comp j) r s P hP h rr ss hr hs

/-- Scalar extension of an integral matrix action over arbitrary
commutative rings. Unlike the residual map, the target need not
be a field. -/
def integralScalarExtension {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (r : G →* Matrix (Fin 2) (Fin 2) A) :
    G →* Matrix (Fin 2) (Fin 2) B where
  toFun g := (r g).map j
  map_one' := by simp [map_one]
  map_mul' g h := by rw [map_mul]; exact Matrix.map_mul

theorem reduction_scalar_extension {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (red : B →+* k)
    (r : G →* Matrix (Fin 2) (Fin 2) A) :
    Manuscript38.reductionRepresentation red (integralScalarExtension j r) =
      Manuscript38.reductionRepresentation (red.comp j) r := by
  apply MonoidHom.ext
  intro g
  ext i j
  rfl

/-- Distinct integral coefficient rings, embedded in one common
valuation ring. No identification of the two stable lattices is
required, and there is no restriction on the residual characteristic. -/
theorem distinct_coefficient_lattices {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂]
    (j₁ : R₁ →+* R) (j₂ : R₂ →+* R)
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r : G →* Matrix (Fin 2) (Fin 2) R₁)
    (s : G →* Matrix (Fin 2) (Fin 2) R₂)
    (P : Matrix (Fin 2) (Fin 2) L) (hP : IsUnit P.det)
    (h : ∀ g, (r g).map (inc.comp j₁) = P*(s g).map (inc.comp j₂)*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j₁) r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j₂) s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  let r' := integralScalarExtension j₁ r
  let s' := integralScalarExtension j₂ s
  have hc : ∀ g, (r' g).map inc = P*(s' g).map inc*P⁻¹ := by
    intro g
    exact h g
  have hr' : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red r')) (FinalOddness.matrixRep rr) := by
    rw [show r' = integralScalarExtension j₁ r from rfl, reduction_scalar_extension]
    exact hr
  have hs' : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red s')) (FinalOddness.matrixRep ss) := by
    rw [show s' = integralScalarExtension j₂ s from rfl, reduction_scalar_extension]
    exact hs
  exact stable_lattice_semisimplifications inc hi red r' s' P hP hc rr ss hr' hs'

/-- Repeat the comparison over any larger common integral coefficient
ring with its own residue map. -/
theorem distinct_lattices_after_enlargement {R₁ R₂ R' k' : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing R'] [Field k']
    (j₁ : R₁ →+* R) (j₂ : R₂ →+* R) (j : R →+* R')
    (inc : R →+* L) (hi : Function.Injective inc) (red : R' →+* k')
    (r : G →* Matrix (Fin 2) (Fin 2) R₁)
    (s : G →* Matrix (Fin 2) (Fin 2) R₂)
    (P : Matrix (Fin 2) (Fin 2) L) (hP : IsUnit P.det)
    (h : ∀ g, (r g).map (inc.comp j₁) = P*(s g).map (inc.comp j₂)*P⁻¹)
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k')
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation ((red.comp j).comp j₁) r)) (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation ((red.comp j).comp j₂) s)) (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) :=
  distinct_coefficient_lattices j₁ j₂ inc hi (red.comp j) r s P hP h rr ss hr hs


/-- The matrix action of an actual integral representation in its
chosen free rank-two basis. This works over a ring, not only a field. -/
def basisMatrix {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (b : Module.Basis (Fin 2) A V) (r : Representation A G V) :
    G →* Matrix (Fin 2) (Fin 2) A where
  toFun g := LinearMap.toMatrix b b (r g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul,LinearMap.toMatrix_mul]

/-- Integral matrices of the restricted action on an actual stable
submodule equipped with a basis. -/
def stableSubmoduleMatrix {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (r : Representation A G V) (U : Subrepresentation r)
    (b : Module.Basis (Fin 2) A U.toSubmodule) :
    G →* Matrix (Fin 2) (Fin 2) A :=
  basisMatrix b U.toRepresentation

theorem stable_submodule_matrix_entry {A V : Type*} [CommRing A]
    [AddCommGroup V] [Module A V]
    (r : Representation A G V) (U : Subrepresentation r)
    (b : Module.Basis (Fin 2) A U.toSubmodule) (g : G) (i j : Fin 2) :
    stableSubmoduleMatrix r U b g i j = b.repr (U.toRepresentation g (b j)) i := by
  simp [stableSubmoduleMatrix,basisMatrix,LinearMap.toMatrix_apply]

/-- An actual characteristic-zero representation equivalence suffices:
no chosen conjugating matrix is required as an additional hypothesis. -/
theorem common_integral_charpoly_of_equiv
    (inc : R →+* L) (hi : Function.Injective inc)
    (r s : G →* Matrix (Fin 2) (Fin 2) R)
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension inc r))
      (FinalOddness.matrixRep (integralScalarExtension inc s))) :
    ∀ g, (r g).charpoly = (s g).charpoly := by
  intro g
  let rr := integralScalarExtension inc r
  let ss := integralScalarExtension inc s
  have ht : (rr g).trace = (ss g).trace := by
    rw [← ComparisonIntegration.matrix_character,← ComparisonIntegration.matrix_character]
    exact congrFun (Representation.char_iso e) g
  have hd : (rr g).det = (ss g).det := by
    rw [← FinalOddness.matrixRep_det,← FinalOddness.matrixRep_det]
    exact RankTwoSemisimplification.intertwines_det _ _ e.toLinearEquiv
      (fun h v => Representation.IntertwiningMap.isIntertwining _ _
        e.toIntertwiningMap h v) g
  have hp : (rr g).charpoly = (ss g).charpoly := by
    rw [Matrix.charpoly_fin_two,Matrix.charpoly_fin_two,ht,hd]
  change ((r g).map inc).charpoly = ((s g).map inc).charpoly at hp
  rw [Matrix.charpoly_map,Matrix.charpoly_map] at hp
  ext n
  apply hi
  simpa only [Polynomial.coeff_map] using congrArg (fun q : Polynomial L => q.coeff n) hp

/-- Lemma 20 comparison from actual stable lattice bases and an
equivalence after common field extension. Both reductions may be
nonsemisimple; the conclusion concerns their associated gradeds.
The valuation-ring embeddings and the comparison with the original
characteristic-zero realization must be supplied by the caller. -/
theorem actual_stable_submodule_comparison
    {R₁ R₂ V W : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup V] [Module R₁ V] [AddCommGroup W] [Module R₂ W]
    (j₁ : R₁ →+* R) (j₂ : R₂ →+* R)
    (inc : R →+* L) (hi : Function.Injective inc) (red : R →+* k)
    (r : Representation R₁ G V) (s : Representation R₂ G W)
    (U : Subrepresentation r) (T : Subrepresentation s)
    (b : Module.Basis (Fin 2) R₁ U.toSubmodule)
    (c : Module.Basis (Fin 2) R₂ T.toSubmodule)
    (e : Representation.Equiv
      (FinalOddness.matrixRep (integralScalarExtension inc
        (integralScalarExtension j₁ (stableSubmoduleMatrix r U b))))
      (FinalOddness.matrixRep (integralScalarExtension inc
        (integralScalarExtension j₂ (stableSubmoduleMatrix s T c)))))
    (rr ss : G →* Matrix (Fin 2) (Fin 2) k)
    (hr : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j₁) (stableSubmoduleMatrix r U b)))
      (FinalOddness.matrixRep rr))
    (hs : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation (red.comp j₂) (stableSubmoduleMatrix s T c)))
      (FinalOddness.matrixRep ss))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)] :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)) := by
  let r' := integralScalarExtension j₁ (stableSubmoduleMatrix r U b)
  let s' := integralScalarExtension j₂ (stableSubmoduleMatrix s T c)
  have hp := common_integral_charpoly_of_equiv inc hi r' s' e
  have hr' : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red r')) (FinalOddness.matrixRep rr) := by
    dsimp only [r']
    rw [reduction_scalar_extension]
    exact hr
  have hs' : IsSemisimplification (FinalOddness.matrixRep
      (Manuscript38.reductionRepresentation red s')) (FinalOddness.matrixRep ss) := by
    dsimp only [s']
    rw [reduction_scalar_extension]
    exact hs
  apply AssociatedGradedComparison.arbitrary_semisimplification_comparison
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red r'))
    (FinalOddness.matrixRep (Manuscript38.reductionRepresentation red s'))
    (FinalOddness.matrixRep rr) (FinalOddness.matrixRep ss)
    (by simp) (by simp) (by simp) (by simp) hr' hs'
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r' g).map red).trace = ((s' g).map red).trace
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,Matrix.trace_eq_neg_charpoly_nextCoeff,
      Matrix.charpoly_map,Matrix.charpoly_map,hp g]
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    change ((r' g).map red).det = ((s' g).map red).det
    have hpol : ((r' g).map red).charpoly = ((s' g).map red).charpoly := by
      rw [Matrix.charpoly_map,Matrix.charpoly_map,hp g]
    have h := congrArg (fun p : Polynomial k => p.coeff 0) hpol
    simpa [Matrix.charpoly_fin_two] using h


section ActualValuationRings
variable {F E : Type*} [Field F] [Field E]

/-- The canonical map from the pullback of an actual valuation subring
to the common valuation ring along a field embedding. -/
def valuationRingEmbedding (A : ValuationSubring E) (i : F →+* E) :
    A.comap i →+* A where
  toFun x := ⟨i x.val, x.property⟩
  map_zero' := Subtype.ext (map_zero i)
  map_one' := Subtype.ext (map_one i)
  map_add' x y := Subtype.ext (map_add i x.val y.val)
  map_mul' x y := Subtype.ext (map_mul i x.val y.val)

theorem valuation_ring_embedding_commutes
    (A : ValuationSubring E) (i : F →+* E) :
    A.subtype.comp (valuationRingEmbedding A i) =
      i.comp (A.comap i).subtype := by
  ext x
  rfl

theorem valuation_ring_embedding_local
    (A : ValuationSubring E) (i : F →+* E) :
    IsLocalHom (valuationRingEmbedding A i) := by
  constructor
  intro x hx
  obtain ⟨u,hu⟩ := hx
  have hne : (x : F) ≠ 0 := by
    intro h
    have hz : i (x : F) = 0 := by rw [h,map_zero]
    have hh := congrArg (fun y : A => (y : E)) hu
    change (↑(u : A) : E) = i (x : F) at hh
    have hunit : IsUnit ((u : A) : E) := u.isUnit.map A.subtype
    exact hunit.ne_zero (hh.trans hz)
  have hy : (x : F)⁻¹ ∈ A.comap i := by
    change i ((x : F)⁻¹) ∈ A
    rw [map_inv₀]
    have hh := congrArg (fun y : A => (y : E)) hu
    change (↑(u : A) : E) = i (x : F) at hh
    rw [← hh]
    have he : (↑(u : A) : E) * (↑(↑u⁻¹ : A) : E) = 1 := by
      exact congrArg (fun y : A => (y : E)) (Units.mul_inv u)
    have hi : (↑(u : A) : E)⁻¹ = (↑(↑u⁻¹ : A) : E) := by
      have hz : (↑(u : A) : E) ≠ 0 := (u.isUnit.map A.subtype).ne_zero
      apply mul_left_cancel₀ hz
      rw [mul_inv_cancel₀ hz, he]
    rw [hi]
    exact ((↑u⁻¹ : A)).property
  refine IsUnit.of_mul_eq_one ⟨(x : F)⁻¹,hy⟩ ?_
  apply (A.comap i).subtype_injective
  change (x : F) * (x : F)⁻¹ = 1
  exact mul_inv_cancel₀ hne

/-- Construct the residue-field embedding from the local ring map,
rather than taking it as a free-standing ring-hom hypothesis. -/
def valuationResidueEmbedding (A : ValuationSubring E) (i : F →+* E) :
    IsLocalRing.ResidueField (A.comap i) →+* IsLocalRing.ResidueField A := by
  letI := valuation_ring_embedding_local A i
  exact IsLocalRing.ResidueField.map (valuationRingEmbedding A i)

theorem valuation_residue_square
    (A : ValuationSubring E) (i : F →+* E) :
    (valuationResidueEmbedding A i).comp (IsLocalRing.residue (A.comap i)) =
      (IsLocalRing.residue A).comp (valuationRingEmbedding A i) := by
  letI := valuation_ring_embedding_local A i
  exact IsLocalRing.ResidueField.map_comp_residue (valuationRingEmbedding A i)

/-- Reduction after actual valuation-ring scalar extension equals
scalar extension of the original residue-field representation. -/
theorem valuation_lattice_base_change
    (A : ValuationSubring E) (i : F →+* E)
    (r : G →* Matrix (Fin 2) (Fin 2) (A.comap i)) :
    Manuscript38.reductionRepresentation (IsLocalRing.residue A)
      (integralScalarExtension (valuationRingEmbedding A i) r) =
    integralScalarExtension (valuationResidueEmbedding A i)
      (Manuscript38.reductionRepresentation (IsLocalRing.residue (A.comap i)) r) := by
  rw [reduction_scalar_extension, ← valuation_residue_square]
  apply MonoidHom.ext
  intro g
  ext a b
  rfl

end ActualValuationRings

end
end PaperIII.StableLatticeAssembly
