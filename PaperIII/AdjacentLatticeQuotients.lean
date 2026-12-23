import Mathlib

/-! Revised Lemma 6.2: actual quotient modules in the adjacent-lattice
argument. Take S = R[G], M = L, and pi a nonzero uniformizer acting
injectively. All maps are S-linear, not just R-linear. The composition
factor comparison and finite commensurability chain are separate tasks.
Candidate; not a manuscript certificate. -/
namespace PaperIII.AdjacentLatticeQuotients
noncomputable section

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- Inclusion of the intermediate quotient A/B into M/B. -/
def intermediateInclusion (B A : Submodule S M) :
    (A ⧸ B.comap A.subtype) →ₗ[S] (M ⧸ B) :=
  (B.comap A.subtype).mapQ B A.subtype le_rfl

/-- The actual short exact sequence of quotient modules
0 → A/B → M/B → M/A → 0, for B ≤ A. -/
theorem intermediate_exact (B A : Submodule S M) (h : B ≤ A) :
    Function.Injective (intermediateInclusion B A) ∧
    (intermediateInclusion B A).range = (Submodule.factor h).ker ∧
    Function.Surjective (Submodule.factor h) := by
  refine ⟨?_, ?_, Submodule.factor_surjective h⟩
  · apply LinearMap.ker_eq_bot.mp
    unfold intermediateInclusion
    rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · unfold intermediateInclusion
    change ((B.comap A.subtype).mapQ B A.subtype le_rfl).range =
      (B.mapQ A (LinearMap.id : M →ₗ[S] M) h).ker
    rw [Submodule.range_mapQ, Submodule.ker_mapQ]
    simp

section CentralScalar
variable {R : Type*} [CommRing R] [Algebra R S] (pi : R)

/-- Multiplication by the scalar from the coefficient ring, as a map
of modules over the (possibly noncommutative) algebra S. -/
def uniformizerAction : M →ₗ[S] M where
  toFun x := (algebraMap R S pi) • x
  map_add' x y := smul_add _ _ _
  map_smul' c x := by
    change (algebraMap R S pi) • (c • x) =
      c • ((algebraMap R S pi) • x)
    rw [← mul_smul, ← mul_smul, (Algebra.commutes pi c).eq]

/-- The actual image pi A as a submodule of pi M. -/
def scaledSubmodule (A : Submodule S M) :
    Submodule S (uniformizerAction (S := S) (M := M) pi).range :=
  (A.map (uniformizerAction (S := S) (M := M) pi)).comap
    (uniformizerAction (S := S) (M := M) pi).range.subtype

/-- Multiplication by pi identifies the two actual quotient modules
M/A and pi M/pi A. The injectivity assumption is exactly torsion
freeness at pi; no rank restriction or semisimplicity is imposed. -/
def uniformizerQuotientEquiv
    (hpi : Function.Injective (uniformizerAction (S := S) (M := M) pi))
    (A : Submodule S M) :
    (M ⧸ A) ≃ₗ[S]
      ((uniformizerAction (S := S) (M := M) pi).range ⧸ scaledSubmodule pi A) := by
  let f := uniformizerAction (S := S) (M := M) pi
  let e : M ≃ₗ[S] f.range := LinearEquiv.ofInjective f hpi
  apply Submodule.Quotient.equiv A (scaledSubmodule pi A) e
  ext x
  change x ∈ A.map e.toLinearMap ↔ (x : M) ∈ A.map f
  constructor
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    refine Submodule.mem_map.mpr ⟨y, hy, ?_⟩
    have h := congrArg (fun z : f.range => (z : M)) hyx
    simpa only [LinearEquiv.coe_coe, e, LinearEquiv.ofInjective_apply] using h
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    refine Submodule.mem_map.mpr ⟨y, hy, ?_⟩
    apply Subtype.ext
    simpa only [LinearEquiv.coe_coe, e, LinearEquiv.ofInjective_apply] using hyx

end CentralScalar
end
end PaperIII.AdjacentLatticeQuotients
