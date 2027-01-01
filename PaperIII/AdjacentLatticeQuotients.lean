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
    rw [← mul_smul, ← mul_smul, Algebra.commutes pi c]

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

/-- Iterated image pi^n M, kept as an actual S-submodule. -/
def uniformizerPowerImage : ℕ → Submodule S M
  | 0 => ⊤
  | n + 1 => (uniformizerPowerImage n).map
      (uniformizerAction (S := S) (M := M) pi)

/-- A finite commensurability bound gives a chain from M to A
whose successive terms contain the uniformizer multiple of the preceding
term. In particular the adjacent quotient argument applies at every edge.
The bound is the usual pi^k M ≤ A, not an assumption of factor equality. -/
theorem finiteAdjacentChain (A : Submodule S M) (k : ℕ)
    (hbound : uniformizerPowerImage (S := S) (M := M) pi k ≤ A) :
    ∃ C : ℕ → Submodule S M,
      C 0 = ⊤ ∧ C k = A ∧
      ∀ i : ℕ, C (i + 1) ≤ C i ∧
        (C i).map (uniformizerAction (S := S) (M := M) pi) ≤ C (i + 1) := by
  let f := uniformizerAction (S := S) (M := M) pi
  have hstable : A.map f ≤ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact A.smul_mem (algebraMap R S pi) hy
  have hstep : ∀ i : ℕ,
      uniformizerPowerImage (S := S) (M := M) pi (i + 1) ≤
        uniformizerPowerImage (S := S) (M := M) pi i := by
    intro i
    induction i with
    | zero =>
      exact le_top
    | succ i ih =>
      exact Submodule.map_mono ih
  refine ⟨fun i => A ⊔ uniformizerPowerImage pi i, ?_, ?_, ?_⟩
  · change A ⊔ ⊤ = ⊤
    exact sup_top_eq A
  · exact sup_eq_left.mpr hbound
  · intro i
    constructor
    · exact sup_le_sup_left (hstep i) A
    · change (A ⊔ uniformizerPowerImage pi i).map f ≤
        A ⊔ (uniformizerPowerImage pi i).map f
      rw [Submodule.map_sup]
      exact sup_le_sup_right hstable _

end CentralScalar

/-- The actual successive quotient of a composition series of S-submodules.
For finite index sets the product of these factors is their direct sum. -/
abbrev compositionFactor (s : CompositionSeries (Submodule S M))
    (i : Fin s.length) :=
  (s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype

/-- Jordan–Hölder yields an actual S-linear equivalence of the finite
products of the successive quotients for two series with the same
endpoints. In the application S = R[G] this is equivariant, including
in positive characteristic; no character or trace comparison is used.
The adjacent-lattice cancellation and existence of series are separate
obligations. Candidate towards revised Lemma 6.2, not its certificate. -/
theorem compositionSeries_factor_product_equiv
    (s t : CompositionSeries (Submodule S M))
    (hhead : s.head = t.head) (hlast : s.last = t.last) :
    Nonempty ((∀ i : Fin s.length, compositionFactor s i) ≃ₗ[S]
      (∀ j : Fin t.length, compositionFactor t j)) := by
  classical
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s t hhead hlast
  let f : ∀ i : Fin s.length,
      compositionFactor s i ≃ₗ[S] compositionFactor t (e i) :=
    fun i => JordanHolderLattice.Iso.linearEquiv (he i)
  exact ⟨(LinearEquiv.piCongrRight f).trans
    (LinearEquiv.piCongrLeft S (compositionFactor t) e)⟩

end
end PaperIII.AdjacentLatticeQuotients
