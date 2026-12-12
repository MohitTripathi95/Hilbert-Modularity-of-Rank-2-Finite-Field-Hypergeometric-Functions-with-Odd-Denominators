import CebotarevDensity.Main
import PaperIII.AbsoluteGaloisQuotients
import PaperIII.AbsoluteFrobeniusCompactness
import PaperIII.ArithmeticFrobeniusRestriction
import PaperIII.ArithmeticContinuityAndTwists
import PaperIII.EdgeDescentAssembly
import PaperIII.LevelFiveDescent
import PaperIII.EulerEdgeTraceIntegration
import PaperIII.Manuscript37EdgeIntegration
/-! Conditional port gate: actual external Chebotarev theorem, not a new
axiom. The finite arithmetic extension is explicit. For global absolute
Galois applications the quotient-to-extension and density-one specialization
remain to be supplied. -/
namespace PaperIII.ExternalChebotarevBridge
open NumberField Chebotarev
noncomputable section
variable {K L k : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field k]

theorem frobenius_outside_finite (B : Set (Ideal (𝓞 K))) (hB : B.Finite)
    (g : L ≃ₐ[K] L) :
    ∃ p : Ideal (𝓞 K), p ∉ B ∧ p.IsPrime ∧ UnramifiedIn K L p ∧
      frobeniusClass K L p = ConjClasses.mk g := by
  have hi := infinite_setOf_frobenius_class (K := K) (L := L) (ConjClasses.mk g)
  obtain ⟨p,hp⟩ := (hi.diff hB).nonempty
  exact ⟨p,hp.2,hp.1.1,hp.1.2.1,hp.1.2.2⟩

theorem finite_galois_trace_comparison
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite)
    (ht : ∀ (p : Ideal (𝓞 K)), p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    ∀ g, (r g).trace = (s g).trace := by
  intro g
  obtain ⟨p,hp,hpr,hu,hf⟩ := frobenius_outside_finite B hB g
  exact ht p hp hpr hu g hf

theorem finite_galois_residual_iso
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite) (h2 : (2:k) ≠ 0)
    (ht : ∀ (p : Ideal (𝓞 K)), p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply ComparisonIntegration.rank_two_matrix_charpoly_iso
  intro g
  exact residual_charpoly_of_joint_image_trace r s h2
    (finite_galois_trace_comparison r s B hB ht) g

/-- Every Frobenius class meets any set of Dirichlet density one. This
does not replace density one by the stronger cofinite hypothesis. -/
theorem frobenius_in_density_one (S : Set (Ideal (𝓞 K)))
    (hS : HasDirichletDensity S 1) (g : L ≃ₐ[K] L) :
    ∃ p ∈ S, p.IsPrime ∧ UnramifiedIn K L p ∧
      frobeniusClass K L p = ConjClasses.mk g := by
  let A : Set (Ideal (𝓞 K)) :=
    {p | p.IsPrime ∧ UnramifiedIn K L p ∧ frobeniusClass K L p = ConjClasses.mk g}
  have hA : HasDirichletDensity A
      ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) :=
    chebotarev_density (ConjClasses.mk g)
  by_contra hn
  have hd : Disjoint S A := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hpa
    exact hn ⟨p,hp,hpa⟩
  have hu := HasDirichletDensity.union_of_disjoint hd hS hA
  have hle := HasLowerDirichletDensity.mono
    (Set.subset_univ (S ∪ A)) hu.hasLower (hasDirichletDensity_univ K).hasLower
  have hpos : 0 < (Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card (L ≃ₐ[K] L) := by
    apply div_pos
    · haveI : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
      exact_mod_cast (Nat.card_pos (α := (ConjClasses.mk g).carrier))
    · exact_mod_cast Nat.card_pos (α := L ≃ₐ[K] L)
  linarith

theorem density_one_finite_trace_comparison
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    (S : Set (Ideal (𝓞 K))) (hS : HasDirichletDensity S 1)
    (ht : ∀ p ∈ S, p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    ∀ g, (r g).trace = (s g).trace := by
  intro g
  obtain ⟨p,hp,hpr,hu,hf⟩ := frobenius_in_density_one S hS g
  exact ht p hp hpr hu g hf

/-- Finite Galois form of manuscript Lemma 9, using density one. -/
theorem density_one_finite_residual_iso
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (S : Set (Ideal (𝓞 K))) (hS : HasDirichletDensity S 1) (h2 : (2:k) ≠ 0)
    (ht : ∀ p ∈ S, p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply ComparisonIntegration.rank_two_matrix_charpoly_iso
  intro g
  exact residual_charpoly_of_joint_image_trace r s h2
    (density_one_finite_trace_comparison r s S hS ht) g

/-- The same common Frobenius-polynomial promotion applies when the
realizations factor through one finite Galois quotient. Infinite-image
automorphic compatible systems require the profinite comparison below. -/
theorem finite_galois_compatible_promotion {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] (iota : ∀ i, E →+* C i)
    (r s : ∀ i, (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) (C i))
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite)
    (P Q : Ideal (𝓞 K) → Polynomial E) (i₀ : I)
    (hr : ∀ i p, p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r i g).charpoly = (P p).map (iota i))
    (hs : ∀ i p, p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (s i g).charpoly = (Q p).map (iota i))
    (h₀ : ∀ g, (r i₀ g).charpoly = (s i₀ g).charpoly)
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) := by
  intro i
  apply ComparisonIntegration.rank_two_matrix_charpoly_iso
  intro g
  obtain ⟨p,hp,hpr,hu,hf⟩ := frobenius_outside_finite B hB g
  have he : (P p).map (iota i₀) = (Q p).map (iota i₀) := by
    rw [← hr i₀ p hp hpr hu g hf, ← hs i₀ p hp hpr hu g hf]
    exact h₀ g
  have he' : P p = Q p := CompatiblePromotion.polynomial_embedding_injective (iota i₀) he
  rw [hr i p hp hpr hu g hf, hs i p hp hpr hu g hf,he']

/-- Arithmetic comparison of the edge restrictions, followed by
the verified quadratic descent. The actual Euler/motivic trace
identifications and the Hecke-character lift remain explicit inputs. -/
theorem finite_edge_restriction_iso
    (r s : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (B : Set (Ideal (𝓞 K))) (hB : B.Finite) (h2 : (2:k) ≠ 0)
    (ht : ∀ p, p ∉ B → p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :=
  finite_galois_residual_iso r s B hB h2 ht

/-- Actual Chebotarev on every finite Galois quotient gives density
of the union of global Frobenius conjugacy classes. The quotient
maps, neighborhood-basis property and Frobenius compatibility are
explicit so the absolute Galois specialization can be audited. -/
theorem dense_from_arithmetic_quotients {G J : Type*} [Group G] [TopologicalSpace G]
    (M : J → Type*) [∀ j, Field (M j)] [∀ j, NumberField (M j)]
    [∀ j, Algebra K (M j)] [∀ j, IsGalois K (M j)]
    (q : ∀ j, G →* (M j ≃ₐ[K] M j))
    (hq : ∀ j, Function.Surjective (q j))
    (S : Set G) (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (hbase : ∀ x U, IsOpen U → x ∈ U → ∃ j, ∀ y, q j y = q j x → y ∈ U)
    (hfrob : ∀ j p, p ∈ D → p.IsPrime → UnramifiedIn K (M j) p →
      ∃ f ∈ S, frobeniusClass K (M j) p = ConjClasses.mk (q j f)) :
    Dense (DenseFrobeniusPromotion.conjugates S) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨j,hj⟩ := hbase x U hU hx
  obtain ⟨p,hp,hpr,hu,hf⟩ := frobenius_in_density_one (L := M j) D hD (q j x)
  obtain ⟨f,hs,hf'⟩ := hfrob j p hp hpr hu
  have hc : IsConj (q j f) (q j x) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hf'.symm.trans hf)
  obtain ⟨c,hc'⟩ := isConj_iff.mp hc
  obtain ⟨z,hz⟩ := hq j c
  refine ⟨z*f*z⁻¹, hj _ ?_, ⟨f,hs,z,rfl⟩⟩
  rw [map_mul,map_mul,map_inv,hz,hc']

/-- The arithmetic trace comparison on an actual finite Galois quotient
of the quadratic restriction, combined with verified Schur descent. -/
theorem arithmetic_edge_quadratic_descent {G Q : Type*} [Group G] [Group Q] [IsAlgClosed k]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep r).comp q.ker.subtype)]
    [Representation.IsSemisimpleRepresentation (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep s).comp q.ker.subtype)]
    (f : q.ker →* (L ≃ₐ[K] L))
    (rr ss : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) k)
    (hr : ∀ g : q.ker, r g.val = rr (f g))
    (hs : ∀ g : q.ker, s g.val = ss (f g))
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1) (h2 : (2:k) ≠ 0)
    (ht : ∀ p ∈ D, p.IsPrime → UnramifiedIn K L p →
      ∀ g : L ≃ₐ[K] L, frobeniusClass K L p = ConjClasses.mk g →
        (rr g).trace = (ss g).trace) :
    ∃ (delta : G →* kˣ) (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)),
      (delta = 1 ∨ delta = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        (delta g:k) • e (FinalOddness.matrixRep s g v) := by
  have htrace := density_one_finite_trace_comparison rr ss D hD ht
  have hpoly := residual_charpoly_of_joint_image_trace rr ss h2 htrace
  apply EdgeDescentAssembly.edge_from_restriction_coefficients q hq hQ
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) (by simp)
  · intro g
    change (FinalOddness.matrixRep r).character g.val =
      (FinalOddness.matrixRep s).character g.val
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character,hr,hs]
    exact htrace (f g)
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det,hr,hs]
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hpoly (f g))
    simpa [Matrix.charpoly_fin_two] using hh

/-- Manuscript Lemma 9 comparison from actual finite arithmetic
quotients and a density-one prime set. The quotient topology and
Frobenius realization still have to be instantiated for G_F. -/
theorem arithmetic_residual_comparison {G J : Type*}
    [Group G] [TopologicalSpace G] [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (M : J → Type*) [∀ j, Field (M j)] [∀ j, NumberField (M j)]
    [∀ j, Algebra K (M j)] [∀ j, IsGalois K (M j)]
    (q : ∀ j, G →* (M j ≃ₐ[K] M j))
    (hq : ∀ j, Function.Surjective (q j))
    (S : Set G) (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (hbase : ∀ x U, IsOpen U → x ∈ U → ∃ j, ∀ y, q j y = q j x → y ∈ U)
    (hfrob : ∀ j p, p ∈ D → p.IsPrime → UnramifiedIn K (M j) p →
      ∃ f ∈ S, frobeniusClass K (M j) p = ConjClasses.mk (q j f))
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ g ∈ S, (r g).trace = (s g).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :=
  ArithmeticContinuityAndTwists.dense_frobenius_comparison r s S
    (dense_from_arithmetic_quotients M q hq S D hD hbase hfrob) h2 hr hs ht

/-- Manuscript Lemma 32's infinite-image comparison, using
actual arithmetic density on all finite quotients rather than
assuming density of the Frobenius set. -/
theorem arithmetic_compatible_promotion {G J E I : Type*}
    [Group G] [TopologicalSpace G] [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, ContinuousAdd (C i)]
    (M : J → Type*) [∀ j, Field (M j)] [∀ j, NumberField (M j)]
    [∀ j, Algebra K (M j)] [∀ j, IsGalois K (M j)]
    (q : ∀ j, G →* (M j ≃ₐ[K] M j))
    (hq : ∀ j, Function.Surjective (q j))
    (S : Set G) (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (hbase : ∀ x U, IsOpen U → x ∈ U → ∃ j, ∀ y, q j y = q j x → y ∈ U)
    (hfrob : ∀ j p, p ∈ D → p.IsPrime → UnramifiedIn K (M j) p →
      ∃ f ∈ S, frobeniusClass K (M j) p = ConjClasses.mk (q j f))
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (C i))
    (P Q : G → Polynomial E) (i₀ : I)
    (hr : CompatiblePromotion.CompatiblePolynomials iota r S P)
    (hs : CompatiblePromotion.CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly)
    (h2 : ∀ i, (2:C i) ≠ 0)
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) :=
  DenseFrobeniusPromotion.dense_compatible_promotion iota r s S
    (dense_from_arithmetic_quotients M q hq S D hD hbase hfrob) P Q i₀ hr hs h₀ h2
    (fun i => ArithmeticContinuityAndTwists.continuous_matrix_trace (r i) (hrt i))
    (fun i => ArithmeticContinuityAndTwists.continuous_matrix_trace (s i) (hst i))
    (fun i x h => matrix_rep_trace_conj (r i) x h)
    (fun i x h => matrix_rep_trace_conj (s i) x h)

/-- Specialization of the density theorem to the actual absolute Galois
group with its Krull topology. Frobenius realization across the finite
extensions is the remaining arithmetic input, not an assumed density. -/
theorem actual_absolute_galois_density
    (S : Set (AbsoluteGaloisQuotients.AbsGal K))
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (hfrob : ∀ (j : AbsoluteGaloisQuotients.FiniteNormal K) p,
      p ∈ D → p.IsPrime → UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p →
      ∃ f ∈ S, frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p =
        ConjClasses.mk (AbsoluteGaloisQuotients.restriction K j f)) :
    Dense (DenseFrobeniusPromotion.conjugates S) :=
  dense_from_arithmetic_quotients
    (G := AbsoluteGaloisQuotients.AbsGal K)
    (J := AbsoluteGaloisQuotients.FiniteNormal K)
    (fun j => ↥(AbsoluteGaloisQuotients.extension K j))
    (fun j => AbsoluteGaloisQuotients.restriction K j)
    (fun j => AbsoluteGaloisQuotients.restriction_surjective K j) S D hD
    (AbsoluteGaloisQuotients.restriction_neighborhood_basis K)
    (fun j p hp hpr hu => hfrob j p hp hpr hu)

/-- Actual Frobenius classes are compatible with restriction between
finite Galois extensions. The same upstairs prime determines both. -/
theorem arithmetic_class_restriction {E : Type*} [Field E] [NumberField E]
    [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsGalois K E]
    (p : Ideal (𝓞 K)) [p.IsPrime]
    (hE : UnramifiedIn K E p) (hL : UnramifiedIn K L p)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p]
    (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ P) :
    frobeniusClass K L p = ConjClasses.mk σ ∧
      frobeniusClass K E p = ConjClasses.mk (σ.restrictNormal E) := by
  let Q : Ideal (𝓞 E) := P.under (𝓞 E)
  letI : Q.IsPrime := inferInstance
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot P Q p
  refine ⟨frobeniusClass_eq_mk_of_isArithFrobAt K L p hL σ P hσ inferInstance, ?_⟩
  exact frobeniusClass_eq_mk_of_isArithFrobAt K E p hE (σ.restrictNormal E) Q
    (ArithmeticFrobeniusRestriction.isArithFrobAt_restrict P σ hσ) inferInstance

/-- Simultaneous global lifts of arithmetic Frobenius conjugacy
classes, using actual profinite compactness. The finite witness
condition will be supplied by a common compositum and restriction
of arithmetic Frobenius even at ramified upstairs primes. -/
def FrobeniusConstraint (p : Ideal (𝓞 K))
    (j : AbsoluteGaloisQuotients.FiniteNormal K) :
    Set (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) :=
  {g | UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p →
    frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p = ConjClasses.mk g}

theorem global_frobenius_lift_of_finite_witnesses (p : Ideal (𝓞 K))
    (hfin : ∀ s : Finset (AbsoluteGaloisQuotients.FiniteNormal K),
      ∃ f : AbsoluteGaloisQuotients.AbsGal K, ∀ j ∈ s,
        AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j) :
    ∃ f : AbsoluteGaloisQuotients.AbsGal K, ∀ j,
      UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p →
      frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p =
        ConjClasses.mk (AbsoluteGaloisQuotients.restriction K j f) :=
  AbsoluteFrobeniusCompactness.simultaneous_lift K (FrobeniusConstraint p) hfin

/-- The union of compatible arithmetic Frobenius lifts over a
density-one prime set, with no separately assumed density or class
coverage. The only remaining construction input is finite witnesses. -/
theorem global_frobenius_density_of_finite_witnesses
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (hfin : ∀ p ∈ D, p.IsPrime → p ≠ ⊥ →
      ∀ s : Finset (AbsoluteGaloisQuotients.FiniteNormal K),
        ∃ f : AbsoluteGaloisQuotients.AbsGal K, ∀ j ∈ s,
          AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j) :
    Dense (DenseFrobeniusPromotion.conjugates
      {f : AbsoluteGaloisQuotients.AbsGal K | ∃ p ∈ D, p.IsPrime ∧
        ∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j}) := by
  apply actual_absolute_galois_density _ D hD
  intro j p hp hpr hu
  obtain ⟨f,hf⟩ := global_frobenius_lift_of_finite_witnesses p
    (hfin p hp hpr hu.1)
  exact ⟨f, ⟨p,hp,hpr,hf⟩, hf j hu⟩

/-- Every finite family of actual arithmetic Frobenius constraints has
a witness. Choose one prime in the common finite normal compositum,
take its arithmetic Frobenius (the compositum may be ramified), and
restrict to each unramified subextension. -/
theorem finite_arithmetic_frobenius_witness (p : Ideal (𝓞 K)) [p.IsPrime]
    (hp : p ≠ ⊥) (s : Finset (AbsoluteGaloisQuotients.FiniteNormal K)) :
    ∃ f : AbsoluteGaloisQuotients.AbsGal K, ∀ j ∈ s,
      AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j := by
  obtain ⟨m,hm⟩ := AbsoluteFrobeniusCompactness.finite_common_extension K s
  let M := AbsoluteGaloisQuotients.extension K m
  obtain ⟨P,_,hPp,hPcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) p ⊥ (by simp)
  letI : P.IsPrime := hPp
  letI : P.LiesOver p := ⟨hPcomap.symm⟩
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp P
  letI : Finite ((𝓞 M) ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hPne
  let σ : M ≃ₐ[K] M := arithFrobAt (𝓞 K) (M ≃ₐ[K] M) P
  have hσ : IsArithFrobAt (𝓞 K) σ P :=
    IsArithFrobAt.arithFrobAt (𝓞 K) (M ≃ₐ[K] M) P
  obtain ⟨f,hf⟩ := AbsoluteGaloisQuotients.restriction_surjective K m σ
  refine ⟨f,?_⟩
  intro j hj
  change UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p → _
  intro hu
  let E := AbsoluteGaloisQuotients.extension K j
  letI : Algebra E M := (IntermediateField.inclusion (hm j hj)).toRingHom.toAlgebra
  letI : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower E M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq' rfl
  let Q : Ideal (𝓞 E) := P.under (𝓞 E)
  letI : Q.IsPrime := inferInstance
  letI : P.LiesOver Q := Ideal.over_under (A := 𝓞 E) (P := P)
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot P Q p
  have hcomp : AbsoluteGaloisQuotients.restriction K j f =
      (AbsoluteGaloisQuotients.restriction K m f).restrictNormal E := by
    first
    | exact IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E M f
    | exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E M f).symm
  rw [hf] at hcomp
  rw [hcomp]
  exact frobeniusClass_eq_mk_of_isArithFrobAt K E p hu (σ.restrictNormal E) Q
    (ArithmeticFrobeniusRestriction.isArithFrobAt_restrict P σ hσ) inferInstance

/-- Global arithmetic Frobenius lift at every nonzero prime. -/
theorem actual_global_frobenius_lift (p : Ideal (𝓞 K)) [p.IsPrime]
    (hp : p ≠ ⊥) :
    ∃ f : AbsoluteGaloisQuotients.AbsGal K, ∀ j,
      AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j :=
  global_frobenius_lift_of_finite_witnesses p (finite_arithmetic_frobenius_witness p hp)

/-- Chebotarev density of actual simultaneous Frobenius lifts. -/
theorem actual_global_frobenius_density
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1) :
    Dense (DenseFrobeniusPromotion.conjugates
      {f : AbsoluteGaloisQuotients.AbsGal K | ∃ p ∈ D, p.IsPrime ∧
        ∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j}) :=
  global_frobenius_density_of_finite_witnesses D hD
    (fun p _ hp hne => by
      letI := hp
      exact finite_arithmetic_frobenius_witness p hne)

/-- Actual absolute Galois form of the manuscript residual comparison.
Agreement is tested on simultaneous arithmetic Frobenius lifts above
a Dirichlet-density-one set of primes. -/
theorem actual_residual_trace_iso
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ p ∈ D, p.IsPrime → ∀ f : AbsoluteGaloisQuotients.AbsGal K,
      (∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j) →
      (r f).trace = (s f).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply ArithmeticContinuityAndTwists.dense_frobenius_comparison r s _
    (actual_global_frobenius_density D hD) h2 hr hs
  rintro f ⟨p,hp,hpr,hf⟩
  exact ht p hp hpr f hf

/-- Promotion using actual global Frobenius density, with the
automorphic compatible realization represented by the second system. -/
theorem actual_compatible_system_promotion {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, ContinuousAdd (C i)]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (P Q : AbsoluteGaloisQuotients.AbsGal K → Polynomial E) (i₀ : I)
    (S : Set (AbsoluteGaloisQuotients.AbsGal K))
    (hS : S = {f | ∃ p ∈ D, p.IsPrime ∧
      ∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j})
    (hr : CompatiblePromotion.CompatiblePolynomials iota r S P)
    (hs : CompatiblePromotion.CompatiblePolynomials iota s S Q)
    (h₀ : ∀ g ∈ S, (r i₀ g).charpoly = (s i₀ g).charpoly)
    (h2 : ∀ i, (2:C i) ≠ 0)
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) := by
  have hd : Dense (DenseFrobeniusPromotion.conjugates S) := by
    rw [hS]
    exact actual_global_frobenius_density D hD
  exact DenseFrobeniusPromotion.dense_compatible_promotion iota r s S hd P Q i₀ hr hs h₀ h2
    (fun i => ArithmeticContinuityAndTwists.continuous_matrix_trace (r i) (hrt i))
    (fun i => ArithmeticContinuityAndTwists.continuous_matrix_trace (s i) (hst i))
    (fun i x h => matrix_rep_trace_conj (r i) x h)
    (fun i x h => matrix_rep_trace_conj (s i) x h)

/-- Actual arithmetic density supplies all trace values needed by
Lemma 48's finite-field descent, not just a chosen finite sample. -/
theorem actual_level_five_residual_model {a b : Type*}
    [Field a] [Field b] [Algebra a b] [Fintype a] [Fintype b]
    [FiniteDimensional a b] [IsGalois a b]
    [TopologicalSpace b] [T2Space b] [ContinuousAdd b]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) b)
    (hr : Continuous r) (h2 : (2:a) ≠ 0)
    (ha : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (ht : ∀ p ∈ D, p.IsPrime → ∀ f : AbsoluteGaloisQuotients.AbsGal K,
      (∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j) →
      ∃ t : a, algebraMap a b t = (r f).trace) :
    ∃ (B : Module.Basis (Fin 2) b (Fin 2 → b))
      (s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) a),
      ∀ g, (s g).map (algebraMap a b) =
        LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
  apply LevelFiveDescent.level_five_residual_model r hr h2 ha _
    (actual_global_frobenius_density D hD)
  rintro f ⟨p,hp,hpr,hf⟩
  exact ht p hp hpr f hf

/-- Pass the actual density-one trace comparison over the cyclotomic
field through a surjective identification of its absolute Galois
group with the quadratic restriction kernel. The geometric trace
input and the kernel identification remain explicit. -/
theorem actual_edge_quadratic_from_cyclotomic {G Q : Type*} [Group G] [Group Q]
    [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (u : AbsoluteGaloisQuotients.AbsGal K →* q.ker) (hu : Function.Surjective u)
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsIrreducible (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep r).comp q.ker.subtype)]
    [Representation.IsSemisimpleRepresentation (show Representation k q.ker (Fin 2 → k) from
      (FinalOddness.matrixRep s).comp q.ker.subtype)]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (h2 : (2:k) ≠ 0)
    (hr : Continuous (r.comp (q.ker.subtype.comp u)))
    (hs : Continuous (s.comp (q.ker.subtype.comp u)))
    (ht : ∀ p ∈ D, p.IsPrime → ∀ f : AbsoluteGaloisQuotients.AbsGal K,
      (∀ j, AbsoluteGaloisQuotients.restriction K j f ∈ FrobeniusConstraint p j) →
      (r (u f).val).trace = (s (u f).val).trace) :
    ∃ (chi : G →* kˣ) (e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k)),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, FinalOddness.matrixRep r g (e v) =
        (chi g:k) • e (FinalOddness.matrixRep s g v) := by
  let R := r.comp (q.ker.subtype.comp u)
  let T := s.comp (q.ker.subtype.comp u)
  have he := DenseFrobeniusPromotion.dense_class_functions _
    (actual_global_frobenius_density D hD)
    (fun g => (R g).trace) (fun g => (T g).trace)
    (ArithmeticContinuityAndTwists.continuous_matrix_trace R hr)
    (ArithmeticContinuityAndTwists.continuous_matrix_trace T hs)
    (fun x h => matrix_rep_trace_conj R x h)
    (fun x h => matrix_rep_trace_conj T x h)
    (by
      rintro f ⟨p,hp,hpr,hf⟩
      exact ht p hp hpr f hf)
  have htrace : ∀ g : q.ker, (r.comp q.ker.subtype g).trace =
      (s.comp q.ker.subtype g).trace := by
    intro g
    obtain ⟨f,hf⟩ := hu g
    subst g
    exact congrFun he f
  have hp := residual_charpoly_of_joint_image_trace
    (r.comp q.ker.subtype) (s.comp q.ker.subtype) h2 htrace
  apply EdgeDescentAssembly.edge_from_restriction_coefficients q hq hQ
    (FinalOddness.matrixRep r) (FinalOddness.matrixRep s) (by simp)
  · intro g
    change (FinalOddness.matrixRep r).character g.val =
      (FinalOddness.matrixRep s).character g.val
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    exact htrace g
  · intro g
    rw [FinalOddness.matrixRep_det,FinalOddness.matrixRep_det]
    have hh := congrArg (fun p : Polynomial k => p.coeff 0) (hp g)
    simpa [Matrix.charpoly_fin_two] using hh


/-- Lemma 9 in terms of one chosen arithmetic Frobenius lift per prime.
The choice is required to represent Frobenius in every unramified
finite Galois quotient; equality on all choices is not required. -/
theorem residual_iso_from_chosen_frobenius
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (F : Ideal (𝓞 K) → AbsoluteGaloisQuotients.AbsGal K)
    (hF : ∀ p ∈ D, p.IsPrime → ∀ j,
      AbsoluteGaloisQuotients.restriction K j (F p) ∈ FrobeniusConstraint p j)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ p ∈ D, p.IsPrime → (r (F p)).trace = (s (F p)).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  let S : Set (AbsoluteGaloisQuotients.AbsGal K) :=
    {g | ∃ p ∈ D, p.IsPrime ∧ g = F p}
  have hd : Dense (DenseFrobeniusPromotion.conjugates S) := by
    apply actual_absolute_galois_density S D hD
    intro j p hp hpr hu
    exact ⟨F p, ⟨p,hp,hpr,rfl⟩, hF p hp hpr j hu⟩
  apply ArithmeticContinuityAndTwists.dense_frobenius_comparison r s S hd h2 hr hs
  rintro g ⟨p,hp,hpr,rfl⟩
  exact ht p hp hpr

/-- Lemma 32 with a separate density-one set for each pair of coefficient
places. In particular the excluded residue-characteristic primes may
depend on the realization. The input s is the already existing
semisimple compatible system of the twisted eigenform. -/
theorem actual_pairwise_compatible_promotion {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, ContinuousAdd (C i)]
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (i₀ : I) (D : I → Set (Ideal (𝓞 K)))
    (hD : ∀ i, HasDirichletDensity (D i) 1)
    (F : Ideal (𝓞 K) → AbsoluteGaloisQuotients.AbsGal K)
    (hF : ∀ i p, p ∈ D i → p.IsPrime → ∀ j,
      AbsoluteGaloisQuotients.restriction K j (F p) ∈ FrobeniusConstraint p j)
    (P Q : Ideal (𝓞 K) → Polynomial E)
    (hr : ∀ i p, p ∈ D i → p.IsPrime →
      (r i (F p)).charpoly = (P p).map (iota i) ∧
      (r i₀ (F p)).charpoly = (P p).map (iota i₀))
    (hs : ∀ i p, p ∈ D i → p.IsPrime →
      (s i (F p)).charpoly = (Q p).map (iota i) ∧
      (s i₀ (F p)).charpoly = (Q p).map (iota i₀))
    (h₀ : Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i₀)) (FinalOddness.matrixRep (s i₀))))
    (h2 : ∀ i, (2:C i) ≠ 0)
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i)) (FinalOddness.matrixRep (s i))) := by
  obtain ⟨e⟩ := h₀
  have ht₀ : ∀ g, (r i₀ g).trace = (s i₀ g).trace := by
    intro g
    rw [← ComparisonIntegration.matrix_character, ← ComparisonIntegration.matrix_character]
    exact congrFun (Representation.char_iso e) g
  have hp₀ := residual_charpoly_of_joint_image_trace (r i₀) (s i₀) (h2 i₀) ht₀
  intro i
  apply residual_iso_from_chosen_frobenius (D i) (hD i) F (hF i)
    (r i) (s i) (h2 i) (hrt i) (hst i)
  intro p hp hpr
  have he : (P p).map (iota i₀) = (Q p).map (iota i₀) := by
    rw [← (hr i p hp hpr).2, ← (hs i p hp hpr).2]
    exact hp₀ (F p)
  have hPQ := CompatiblePromotion.polynomial_embedding_injective (iota i₀) he
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
    (hr i p hp hpr).1, (hs i p hp hpr).1, hPQ]

/-- Proposition 19's strictly verified integral congruence is combined
with actual arithmetic density, with no assumed Frobenius coverage.
The two geometric trace identities remain explicit inputs. This
proves the first comparison of Lemma 37 without irreducibility. -/
theorem actual_euler_edge_residual_iso
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    {R : Type*} [CommRing R]
    {A : AbsoluteGaloisQuotients.AbsGal K → Type*}
    [∀ g, Field (A g)] [∀ g, Fintype (A g)]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (F : Ideal (𝓞 K) → AbsoluteGaloisQuotients.AbsGal K)
    (hF : ∀ p ∈ D, p.IsPrime → ∀ j,
      AbsoluteGaloisQuotients.restriction K j (F p) ∈ FrobeniusConstraint p j)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hrt : Continuous r) (hst : Continuous s)
    (P : Ideal R) [P.IsMaximal] (red : (R ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : R) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    (chi : ∀ g, MulChar (A g) R) (t : ∀ g, A g)
    (hc : ∀ p ∈ D, p.IsPrime → chi (F p) ^ (ell^a*d) = 1)
    (hr : ∀ p ∈ D, p.IsPrime → (r (F p)).trace =
      red (Ideal.Quotient.mk P (actualEulerT (chi (F p) ^ m) (t (F p)))))
    (hs : ∀ p ∈ D, p.IsPrime → (s (F p)).trace =
      red (Ideal.Quotient.mk P (actualEulerT ((chi (F p) ^ (ell^a))^b) (t (F p))))) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply residual_iso_from_chosen_frobenius D hD F hF r s h2 hrt hst
  intro p hp hpr
  rw [hr p hp hpr, hs p hp hpr,
    actualEulerT_mod_prime (chi (F p)) ell a d m b hell (hc p hp hpr) hm P hP (t (F p))]


/-- A chosen global arithmetic Frobenius lift, constructed from the
verified finite-extension compatibility and compactness theorem. -/
def chosenArithmeticFrobenius (p : Ideal (𝓞 K)) :
    AbsoluteGaloisQuotients.AbsGal K := by
  classical
  exact if h : p.IsPrime ∧ p ≠ ⊥ then
    letI : p.IsPrime := h.1
    Classical.choose (actual_global_frobenius_lift p h.2)
  else 1

theorem chosen_arithmetic_frobenius_spec (p : Ideal (𝓞 K))
    (hp : p.IsPrime) (j : AbsoluteGaloisQuotients.FiniteNormal K) :
    AbsoluteGaloisQuotients.restriction K j (chosenArithmeticFrobenius p) ∈
      FrobeniusConstraint p j := by
  classical
  intro hu
  letI : p.IsPrime := hp
  have hn : p ≠ ⊥ := hu.1
  unfold chosenArithmeticFrobenius
  rw [dif_pos (show p.IsPrime ∧ p ≠ ⊥ from ⟨hp,hn⟩)]
  exact Classical.choose_spec (actual_global_frobenius_lift p hn) j hu

/-- Lemma 9: no additional choice or coverage hypothesis for Frobenius.
The equality premise is the ordinary equality of unramified traces,
evaluated at the constructed arithmetic lift. -/
theorem residual_iso_from_arithmetic_prime_traces
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (ht : ∀ p ∈ D, p.IsPrime → (r (chosenArithmeticFrobenius p)).trace =
      (s (chosenArithmeticFrobenius p)).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) :=
  residual_iso_from_chosen_frobenius D hD chosenArithmeticFrobenius
    (fun p _ hp j => chosen_arithmetic_frobenius_spec p hp j)
    r s h2 hr hs ht

/-- The algebraic polynomial of the finite-order twist is constructed
from the common trace, determinant and character value, not assumed
as a separate compatible-system polynomial. -/
def twistedFrobPolynomial {E : Type*} [Field E] (a b u : E) : Polynomial E :=
  Polynomial.X^2 - Polynomial.C (u*a)*Polynomial.X + Polynomial.C (u^2*b)

theorem twisted_frob_polynomial_map {E C G : Type*} [Field E] [Field C] [Group G]
    (i : E →+* C) (chi : G →* Cˣ)
    (s : G →* Matrix (Fin 2) (Fin 2) C) (g : G) (a b u : E)
    (ha : (s g).trace = i a) (hb : (s g).det = i b) (hu : (chi g:C) = i u) :
    (TrackCTwists.twist chi s g).charpoly = (twistedFrobPolynomial a b u).map i := by
  rw [Matrix.charpoly_fin_two, TrackCTwists.twist_trace,
    TrackCTwists.twist_det, ha, hb, hu]
  simp [twistedFrobPolynomial]

/-- Lemma 32: construct the twisted Frobenius polynomials at each
pair of coefficient places and use the actual arithmetic lift.
Automorphic Galois realizations and the continuity and semisimplicity
of their twists remain explicit literature/representation inputs. -/
theorem actual_twisted_pairwise_promotion {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, ContinuousAdd (C i)]
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (chi : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* (C i)ˣ)
    (i₀ : I) (D : I → Set (Ideal (𝓞 K)))
    (hD : ∀ i, HasDirichletDensity (D i) 1)
    (P : Ideal (𝓞 K) → Polynomial E)
    (A B U : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∈ D i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i) ∧
      (r i₀ (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i₀))
    (hs : ∀ i p, p ∈ D i → p.IsPrime → ∀ j, j = i ∨ j = i₀ →
      (s j (chosenArithmeticFrobenius p)).trace = iota j (A p) ∧
      (s j (chosenArithmeticFrobenius p)).det = iota j (B p) ∧
      (chi j (chosenArithmeticFrobenius p) : C j) = iota j (U p))
    (h₀ : Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i₀) (s i₀)))))
    (h2 : ∀ i, (2:C i) ≠ 0) (hrt : ∀ i, Continuous (r i))
    (hst : ∀ i, Continuous (TrackCTwists.twist (chi i) (s i)))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i)))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i)))) := by
  apply actual_pairwise_compatible_promotion iota r
    (fun i => TrackCTwists.twist (chi i) (s i)) i₀ D hD
    chosenArithmeticFrobenius
    (fun _ p _ hp j => chosen_arithmetic_frobenius_spec p hp j)
    P (fun p => twistedFrobPolynomial (A p) (B p) (U p)) hr _ h₀ h2 hrt hst
  intro i p hp hpr
  obtain ⟨ha,hb,hu⟩ := hs i p hp hpr i (Or.inl rfl)
  obtain ⟨ha₀,hb₀,hu₀⟩ := hs i p hp hpr i₀ (Or.inr rfl)
  exact ⟨twisted_frob_polynomial_map (iota i) (chi i) (s i) _ _ _ _ ha hb hu,
    twisted_frob_polynomial_map (iota i₀) (chi i₀) (s i₀) _ _ _ _ ha₀ hb₀ hu₀⟩


/-- Unramified Frobenius evaluation in any finite normal quotient
through which a given representation factors. The trace is independent
of the chosen representative of the arithmetic conjugacy class. -/
theorem finite_quotient_frobenius_trace
    (j : AbsoluteGaloisQuotients.FiniteNormal K)
    (r : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    (rj : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Matrix (Fin 2) (Fin 2) k)
    (hr : r = rj.comp (AbsoluteGaloisQuotients.restriction K j))
    (p : Ideal (𝓞 K)) (hp : p.IsPrime)
    (hu : UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p)
    (sigma : AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j)
    (hs : frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p =
      ConjClasses.mk sigma) :
    (r (chosenArithmeticFrobenius p)).trace = (rj sigma).trace := by
  rw [hr]
  change (rj (AbsoluteGaloisQuotients.restriction K j
    (chosenArithmeticFrobenius p))).trace = _
  have hc := chosen_arithmetic_frobenius_spec p hp j hu
  have hh := ConjClasses.mk_eq_mk_iff_isConj.mp (hs.symm.trans hc)
  obtain ⟨z,hz⟩ := isConj_iff.mp hh
  rw [← hz]
  exact matrix_rep_trace_conj rj sigma z

/-- Manuscript Lemma 9 in the finite-quotient formulation of unramified
residual Frobenius traces. Each representation may use its own finite
normal quotient; equality is required only on the density-one set.
No equality at all Galois elements is postulated. -/
theorem manuscript9_unramified_finite_quotient
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (h2 : (2:k) ≠ 0) (hrt : Continuous r) (hst : Continuous s)
    (j l : AbsoluteGaloisQuotients.FiniteNormal K)
    (rj : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Matrix (Fin 2) (Fin 2) k)
    (sl : (AbsoluteGaloisQuotients.extension K l ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K l) →* Matrix (Fin 2) (Fin 2) k)
    (hr : r = rj.comp (AbsoluteGaloisQuotients.restriction K j))
    (hs : s = sl.comp (AbsoluteGaloisQuotients.restriction K l))
    (ht : ∀ p ∈ D, p.IsPrime → ∃
      (hu : UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p)
      (hv : UnramifiedIn K (AbsoluteGaloisQuotients.extension K l) p)
      (a : AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
        AbsoluteGaloisQuotients.extension K j)
      (b : AbsoluteGaloisQuotients.extension K l ≃ₐ[K]
        AbsoluteGaloisQuotients.extension K l),
      frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p = ConjClasses.mk a ∧
      frobeniusClass K (AbsoluteGaloisQuotients.extension K l) p = ConjClasses.mk b ∧
      (rj a).trace = (sl b).trace) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply residual_iso_from_arithmetic_prime_traces D hD r s h2 hrt hst
  intro p hp hpr
  obtain ⟨hu,hv,a,b,ha,hb,he⟩ := ht p hp hpr
  rw [finite_quotient_frobenius_trace j r rj hr p hpr hu a ha,
      finite_quotient_frobenius_trace l s sl hs p hpr hv b hb, he]

/-- Compatibility of the twisted realization, with semisimplicity and
continuity proved from those of the original realization. -/
theorem manuscript32_twist_realizations {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)]
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (chi : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* (C i)ˣ)
    (i₀ : I) (D : I → Set (Ideal (𝓞 K)))
    (hD : ∀ i, HasDirichletDensity (D i) 1)
    (P : Ideal (𝓞 K) → Polynomial E) (A B U : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∈ D i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i) ∧
      (r i₀ (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i₀))
    (hs : ∀ i p, p ∈ D i → p.IsPrime → ∀ j, j = i ∨ j = i₀ →
      (s j (chosenArithmeticFrobenius p)).trace = iota j (A p) ∧
      (s j (chosenArithmeticFrobenius p)).det = iota j (B p) ∧
      (chi j (chosenArithmeticFrobenius p) : C j) = iota j (U p))
    (h₀ : Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i₀) (s i₀)))))
    (h2 : ∀ i, (2:C i) ≠ 0) (hrt : ∀ i, Continuous (r i))
    (hst : ∀ i, Continuous (s i))
    (hc : ∀ i, Continuous (fun g => (chi i g : C i)))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i)))) := by
  letI (i : I) : Representation.IsSemisimpleRepresentation
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i))) :=
    ArithmeticContinuityAndTwists.twist_semisimple (s i) (chi i)
  exact actual_twisted_pairwise_promotion iota r s chi i₀ D hD P A B U hr hs h₀ h2 hrt
    (fun i => ArithmeticContinuityAndTwists.continuous_twist (s i) (chi i) (hst i) (hc i))


/-- An unramified residual trace, expressed through an actual finite normal
unramified quotient. The quotient may depend on the prime. This definition
does not assume a chosen representative of the Frobenius conjugacy class. -/
def HasUnramifiedTrace (r : AbsoluteGaloisQuotients.AbsGal K →*
    Matrix (Fin 2) (Fin 2) k) (p : Ideal (𝓞 K)) (a : k) : Prop :=
  ∃ j : AbsoluteGaloisQuotients.FiniteNormal K,
    ∃ s : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Matrix (Fin 2) (Fin 2) k,
      r = s.comp (AbsoluteGaloisQuotients.restriction K j) ∧
      UnramifiedIn K (AbsoluteGaloisQuotients.extension K j) p ∧
      ∃ sigma, frobeniusClass K (AbsoluteGaloisQuotients.extension K j) p =
        ConjClasses.mk sigma ∧ (s sigma).trace = a

theorem unramified_trace_eq_arithmetic
    (r : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (a : k)
    (h : HasUnramifiedTrace r p a) :
    (r (chosenArithmeticFrobenius p)).trace = a := by
  obtain ⟨j,s,hr,hu,sigma,hf,ha⟩ := h
  exact (finite_quotient_frobenius_trace j r s hr p hp hu sigma hf).trans ha

/-- Lemma 9 over the actual algebraic closure of the residual prime field.
The trace premise is the standard finite unramified quotient formulation;
there is no fixed finite quotient or Frobenius-coverage hypothesis. -/
theorem manuscript9_actual_residual (ell : ℕ) [Fact ell.Prime] (hell : 2 < ell)
    [TopologicalSpace (AlgebraicClosure (ZMod ell))]
    [DiscreteTopology (AlgebraicClosure (ZMod ell))]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsoluteGaloisQuotients.AbsGal K →*
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod ell)))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (hrt : Continuous r) (hst : Continuous s)
    (ht : ∀ p ∈ D, p.IsPrime → ∃ a,
      HasUnramifiedTrace r p a ∧ HasUnramifiedTrace s p a) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r)
      (FinalOddness.matrixRep s)) := by
  have h2 : (2 : AlgebraicClosure (ZMod ell)) ≠ 0 := by
    intro h
    have hz : (2 : ZMod ell) = 0 := (algebraMap (ZMod ell) (AlgebraicClosure (ZMod ell))).injective
      (by rw [map_ofNat,map_zero]; exact h)
    have hd := (CharP.cast_eq_zero_iff (ZMod ell) ell 2).mp (by simpa using hz)
    exact (not_le_of_gt hell) (Nat.le_of_dvd (by decide : 0 < 2) hd)
  apply residual_iso_from_arithmetic_prime_traces D hD r s h2 hrt hst
  intro p hp hpr
  obtain ⟨a,ha,hb⟩ := ht p hp hpr
  rw [unramified_trace_eq_arithmetic r p hpr a ha,
    unramified_trace_eq_arithmetic s p hpr a hb]


/-- Proposition 19 arithmetic bridge at actual primes. The Euler
trace identifications are the remaining geometric inputs; equality of
the residual traces is deduced from the proved integral Euler congruence
and actual Chebotarev, not assumed. -/
theorem manuscript19_residual_from_euler_traces
    {C : Type*} [Field C] [NumberField C]
    [TopologicalSpace k] [T2Space k] [ContinuousAdd k]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (r s : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (P : Ideal (𝓞 C)) [P.IsMaximal] (red : (𝓞 C ⧸ P) →+* k)
    (ell a d m b : ℕ) (hell : ell.Prime) (hP : (ell : 𝓞 C) ∈ P)
    (hm : m % d = (ell^a*b) % d)
    (F : Ideal (𝓞 K) → Type*) [∀ p, Field (F p)] [∀ p, Fintype (F p)]
    (chi : ∀ p, MulChar (F p) (𝓞 C)) (t : ∀ p, F p)
    (hc : ∀ p ∈ D, p.IsPrime → chi p ^ (ell^a*d) = 1)
    (hr : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace r p (red (Ideal.Quotient.mk P (actualEulerT (chi p ^ m) (t p)))))
    (hs : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace s p
        (red (Ideal.Quotient.mk P (actualEulerT ((chi p ^ (ell^a))^b) (t p)))))
    (h2 : (2:k) ≠ 0) (hrt : Continuous r) (hst : Continuous s) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep r) (FinalOddness.matrixRep s)) := by
  apply residual_iso_from_arithmetic_prime_traces D hD r s h2 hrt hst
  intro p hp hpr
  rw [unramified_trace_eq_arithmetic r p hpr _ (hr p hp hpr),
    unramified_trace_eq_arithmetic s p hpr _ (hs p hp hpr),
    actualEulerT_mod_prime (chi p) ell a d m b hell (hc p hp hpr) hm P hP (t p)]


section Edge
open RankTwoSemisimplification Manuscript37EdgeIntegration

/-- Reuse a comparison isomorphism to change the representative of an
associated graded representation. No semisimplification choice is fixed. -/
theorem semisimplification_of_equiv
    {G V W X : Type*} [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
    (r : Representation k G V) (s : Representation k G W)
    (t : Representation k G X) (h : IsSemisimplification r s)
    (e : Representation.Equiv s t) : IsSemisimplification r t := by
  rcases h with ⟨hi,f,hf⟩ | ⟨U,hU,hQ,f,hf⟩
  · left
    refine ⟨hi,f.trans e.toLinearEquiv,?_⟩
    intro g v
    change e.toLinearEquiv (f (r g v)) = t g (e.toLinearEquiv (f v))
    rw [hf g v]
    exact Representation.IntertwiningMap.isIntertwining s t e.toIntertwiningMap g (f v)
  · right
    refine ⟨U,hU,hQ,f.trans e.toLinearEquiv,?_⟩
    intro g v
    change e.toLinearEquiv (f (gradedRep r U g v)) = t g (e.toLinearEquiv (f v))
    rw [hf g v]
    exact Representation.IntertwiningMap.isIntertwining s t e.toIntertwiningMap g (f v)

/-- Actual common prime and quadratic edge descent from an equivalence
of the two residual semisimplifications. The group identification
identifies the quadratic kernel with the actual absolute Galois group
of the cyclotomic field, after a choice of algebraic closure. -/
theorem manuscript37_from_actual_residual_iso
    {E H C G Q : Type*} [Field E] [NumberField E] [Field H] [NumberField H]
    [Field C] [NumberField C] [Algebra E C] [Algebra H C]
    [Group G] [Group Q]
    (P : Ideal (𝓞 C)) [P.IsMaximal]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (a : q.ker ≃* AbsoluteGaloisQuotients.AbsGal K)
    (r : G →* Matrix (Fin 2) (Fin 2) (𝓞 E))
    (s : G →* Matrix (Fin 2) (Fin 2) (𝓞 H))
    (rr ss : AbsoluteGaloisQuotients.AbsGal K →*
      Matrix (Fin 2) (Fin 2) (CommonResidue P))
    (hr : IsSemisimplification ((commonResidualRep P r).comp q.ker.subtype)
      ((FinalOddness.matrixRep rr).comp a.toMonoidHom))
    (hs : IsSemisimplification ((commonResidualRep P s).comp q.ker.subtype)
      ((FinalOddness.matrixRep ss).comp a.toMonoidHom))
    [Representation.IsIrreducible ((FinalOddness.matrixRep rr).comp a.toMonoidHom)]
    (he : Nonempty (Representation.Equiv (FinalOddness.matrixRep rr)
      (FinalOddness.matrixRep ss))) :
    ∃ (chi : G →* (CommonResidue P)ˣ) (eta : G →* ℤˣ)
      (e : (Fin 2 → CommonResidue P) ≃ₗ[CommonResidue P] (Fin 2 → CommonResidue P)),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := CommonResidue P) hQ).comp q) ∧
      (∀ g, eta g * eta g = 1) ∧
      (∀ g, Units.map (Int.castRingHom (CommonResidue P)) (eta g) = chi g) ∧
      (∀ g v, commonResidualRep P r g (e v) =
        (chi g : CommonResidue P) • e (commonResidualRep P s g v)) := by
  obtain ⟨e⟩ := he
  let f : Representation.Equiv ((FinalOddness.matrixRep ss).comp a.toMonoidHom)
      ((FinalOddness.matrixRep rr).comp a.toMonoidHom) :=
    Representation.Equiv.mk e.symm.toLinearEquiv (by
      intro g
      exact e.symm.toIntertwiningMap.isIntertwining' (a g))
  exact common_prime_edge_descent P q hq hQ r s _ hr
    (semisimplification_of_equiv _ _ _ hs f)

/-- Compose the actual arithmetic Euler--Chebotarev bridge with
the common-prime and quadratic descent bridge. The hypotheses hrTrace
and hsTrace are the genuinely geometric motivic trace identification,
not assertions of the desired comparison. -/
theorem manuscript37_from_euler_traces
    {E H C G Q : Type*} [Field E] [NumberField E] [Field H] [NumberField H]
    [Field C] [NumberField C] [Algebra E C] [Algebra H C]
    [Group G] [Group Q]
    (P : Ideal (𝓞 C)) [P.IsMaximal]
    [TopologicalSpace (CommonResidue P)] [T2Space (CommonResidue P)]
    [ContinuousAdd (CommonResidue P)]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (a : q.ker ≃* AbsoluteGaloisQuotients.AbsGal K)
    (r : G →* Matrix (Fin 2) (Fin 2) (𝓞 E))
    (s : G →* Matrix (Fin 2) (Fin 2) (𝓞 H))
    (rr ss : AbsoluteGaloisQuotients.AbsGal K →*
      Matrix (Fin 2) (Fin 2) (CommonResidue P))
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep rr)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep ss)]
    (hr : IsSemisimplification ((commonResidualRep P r).comp q.ker.subtype)
      ((FinalOddness.matrixRep rr).comp a.toMonoidHom))
    (hs : IsSemisimplification ((commonResidualRep P s).comp q.ker.subtype)
      ((FinalOddness.matrixRep ss).comp a.toMonoidHom))
    [Representation.IsIrreducible ((FinalOddness.matrixRep rr).comp a.toMonoidHom)]
    (D : Set (Ideal (𝓞 K))) (hD : HasDirichletDensity D 1)
    (ell b d m n : ℕ) (hell : ell.Prime) (hP : (ell : 𝓞 C) ∈ P)
    (hm : m % d = (ell^b*n) % d)
    (F : Ideal (𝓞 K) → Type*) [∀ p, Field (F p)] [∀ p, Fintype (F p)]
    (chi : ∀ p, MulChar (F p) (𝓞 C)) (t : ∀ p, F p)
    (hc : ∀ p ∈ D, p.IsPrime → chi p ^ (ell^b*d) = 1)
    (hrTrace : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace rr p (algebraMap (𝓞 C ⧸ P) (CommonResidue P)
        (Ideal.Quotient.mk P (actualEulerT (chi p ^ m) (t p)))))
    (hsTrace : ∀ p ∈ D, p.IsPrime →
      HasUnramifiedTrace ss p (algebraMap (𝓞 C ⧸ P) (CommonResidue P)
        (Ideal.Quotient.mk P (actualEulerT ((chi p ^ (ell^b))^n) (t p)))))
    (h2 : (2:CommonResidue P) ≠ 0) (hrt : Continuous rr) (hst : Continuous ss) :
    ∃ (c : G →* (CommonResidue P)ˣ) (eta : G →* ℤˣ)
      (e : (Fin 2 → CommonResidue P) ≃ₗ[CommonResidue P] (Fin 2 → CommonResidue P)),
      (c = 1 ∨ c = (FinalDescent.signCharacter (K := CommonResidue P) hQ).comp q) ∧
      (∀ g, eta g * eta g = 1) ∧
      (∀ g, Units.map (Int.castRingHom (CommonResidue P)) (eta g) = c g) ∧
      (∀ g v, commonResidualRep P r g (e v) =
        (c g : CommonResidue P) • e (commonResidualRep P s g v)) :=
  manuscript37_from_actual_residual_iso P q hq hQ a r s rr ss hr hs
    (manuscript19_residual_from_euler_traces D hD rr ss P
      (algebraMap (𝓞 C ⧸ P) (CommonResidue P)) ell b d m n hell hP hm F chi t hc
      hrTrace hsTrace h2 hrt hst)

end Edge


/-! Source-shaped promotion: a finite exceptional set at each
coefficient place, common algebraic trace, determinant and character
values of the supplied eigenform and finite-order character systems.
The source assumes the one-place identification. Actual construction
of the Hilbert eigenform Galois representations is not asserted here. -/
open Filter Set Topology in
theorem cofinite_dirichlet_density (B : Set (Ideal (𝓞 K))) (hB : B.Finite) :
    HasDirichletDensity Bᶜ 1 := by
  have h₀ := hasDirichletDensity_of_finite K hB
  have h₁ := hasDirichletDensity_univ K
  rw [Chebotarev.HasDirichletDensity] at h₀ h₁ ⊢
  have hlim := h₁.sub h₀
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  have hu := primeIdealZetaSum_union_of_disjoint (S := B) (T := Bᶜ)
    (Set.disjoint_left.mpr (fun x hx hxc => hxc hx)) hs'
  rw [Set.union_compl_self] at hu
  change primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s /
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s -
      primeIdealZetaSum B s / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s =
    primeIdealZetaSum Bᶜ s / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s
  rw [← sub_div]
  congr 1
  linarith [hu]

theorem manuscript32_cofinite_promotion {E I : Type*} [Field E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (chi : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* (C i)ˣ)
    (i₀ : I) (bad : I → Set (Ideal (𝓞 K))) (hbad : ∀ i, (bad i).Finite)
    (P : Ideal (𝓞 K) → Polynomial E) (A B U : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∉ bad i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i))
    (hs : ∀ i p, p ∉ bad i → p.IsPrime →
      (s i (chosenArithmeticFrobenius p)).trace = iota i (A p) ∧
      (s i (chosenArithmeticFrobenius p)).det = iota i (B p) ∧
      (chi i (chosenArithmeticFrobenius p) : C i) = iota i (U p))
    (h₀ : Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i₀) (s i₀))))) 
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    (hc : ∀ i, Continuous (fun g => (chi i g : C i)))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist (chi i) (s i)))) := by
  let D : I → Set (Ideal (𝓞 K)) := fun i => (bad i ∪ bad i₀)ᶜ
  have hd : ∀ i, HasDirichletDensity (D i) 1 :=
    fun i => cofinite_dirichlet_density _ ((hbad i).union (hbad i₀))
  apply manuscript32_twist_realizations iota r s chi i₀ D hd P A B U
    _ _ h₀ (fun i => by norm_num) hrt hst hc
  · intro i p hp hpr
    have h : p ∉ bad i ∪ bad i₀ := hp
    exact ⟨hr i p (fun hi => h (Or.inl hi)) hpr,
      hr i₀ p (fun hi => h (Or.inr hi)) hpr⟩
  · intro i p hp hpr j hj
    have h : p ∉ bad i ∪ bad i₀ := hp
    rcases hj with hj | hj
    · subst j
      exact hs i p (fun hi => h (Or.inl hi)) hpr
    · subst j
      exact hs i₀ p (fun hi => h (Or.inr hi)) hpr


/-! A single algebraic finite-image character, rather than independent
characters at the coefficient places. The finite normal quotient
provides continuity at every realization. -/
def finiteCharacterRealization {E C : Type*} [Field E] [Field C]
    (j : AbsoluteGaloisQuotients.FiniteNormal K)
    (nu : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Eˣ)
    (iota : E →+* C) : AbsoluteGaloisQuotients.AbsGal K →* Cˣ :=
  (Units.map iota).comp (nu.comp (AbsoluteGaloisQuotients.restriction K j))

theorem finiteCharacterRealization_value {E C : Type*} [Field E] [Field C]
    (j : AbsoluteGaloisQuotients.FiniteNormal K)
    (nu : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Eˣ)
    (iota : E →+* C) (g : AbsoluteGaloisQuotients.AbsGal K) :
    (finiteCharacterRealization j nu iota g : C) =
      iota (nu (AbsoluteGaloisQuotients.restriction K j g) : E) := rfl

theorem finiteCharacterRealization_continuous {E C : Type*}
    [Field E] [Field C] [TopologicalSpace C]
    (j : AbsoluteGaloisQuotients.FiniteNormal K)
    (nu : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Eˣ)
    (iota : E →+* C) :
    Continuous (fun g => (finiteCharacterRealization j nu iota g : C)) := by
  have h : Continuous (AbsoluteGaloisQuotients.restriction K j) :=
    InfiniteGalois.restrictNormalHom_continuous (AbsoluteGaloisQuotients.extension K j)
  exact (continuous_of_discreteTopology :
    Continuous (fun a : AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j => iota (nu a : E))).comp h

theorem manuscript32_common_finite_character {E I : Type*} [Field E] [NumberField E]
    {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]
    (iota : ∀ i, E →+* C i)
    (r s : ∀ i, AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) (C i))
    (j : AbsoluteGaloisQuotients.FiniteNormal K)
    (nu : (AbsoluteGaloisQuotients.extension K j ≃ₐ[K]
      AbsoluteGaloisQuotients.extension K j) →* Eˣ)
    (i₀ : I) (bad : I → Set (Ideal (𝓞 K))) (hbad : ∀ i, (bad i).Finite)
    (P : Ideal (𝓞 K) → Polynomial E) (A B : Ideal (𝓞 K) → E)
    (hr : ∀ i p, p ∉ bad i → p.IsPrime →
      (r i (chosenArithmeticFrobenius p)).charpoly = (P p).map (iota i))
    (hs : ∀ i p, p ∉ bad i → p.IsPrime →
      (s i (chosenArithmeticFrobenius p)).trace = iota i (A p) ∧
      (s i (chosenArithmeticFrobenius p)).det = iota i (B p))
    (h₀ : Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i₀))
      (FinalOddness.matrixRep (TrackCTwists.twist
        (finiteCharacterRealization j nu (iota i₀)) (s i₀)))))
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))] :
    ∀ i, Nonempty (Representation.Equiv (FinalOddness.matrixRep (r i))
      (FinalOddness.matrixRep (TrackCTwists.twist
        (finiteCharacterRealization j nu (iota i)) (s i)))) := by
  apply manuscript32_cofinite_promotion iota r s
    (fun i => finiteCharacterRealization j nu (iota i)) i₀ bad hbad P A B
    (fun p => (nu (AbsoluteGaloisQuotients.restriction K j
      (chosenArithmeticFrobenius p)) : E)) hr _ h₀ hrt hst
    (fun i => finiteCharacterRealization_continuous j nu (iota i))
  intro i p hp hpr
  exact ⟨(hs i p hp hpr).1,(hs i p hp hpr).2,
    finiteCharacterRealization_value j nu (iota i) (chosenArithmeticFrobenius p)⟩

/-- The trace assigned at a prime by any finite unramified quotient is
unique, even when the two choices of finite normal extension differ. -/
theorem unramified_trace_unique
    (r : AbsoluteGaloisQuotients.AbsGal K →* Matrix (Fin 2) (Fin 2) k)
    (p : Ideal (𝓞 K)) (hp : p.IsPrime) (a b : k)
    (ha : HasUnramifiedTrace r p a) (hb : HasUnramifiedTrace r p b) :
    a = b :=
  (unramified_trace_eq_arithmetic r p hp a ha).symm.trans
    (unramified_trace_eq_arithmetic r p hp b hb)


end
end PaperIII.ExternalChebotarevBridge
