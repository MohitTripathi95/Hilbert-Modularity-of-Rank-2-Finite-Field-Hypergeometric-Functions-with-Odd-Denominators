import PaperIII.Manuscript20LatticeCompletion
import PaperIII.ArithmeticContinuityAndTwists
import Mathlib
import PaperIII.AlgebraicTracePromotion

-- Automorphic inputs | 2.8, 2.9, 7.8, 7.10, B.1, B.2
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Advance29
open AlgebraicTracePromotion
noncomputable section
set_option maxHeartbeats 3000000

-- A twist can be removed over the very same coefficient field.
theorem untwist {G K : Type*} [Group G] [Field K] (ν : G →* Kˣ)
    (r : G →* Matrix (Fin 2) (Fin 2) K) :
    TrackCTwists.twist ν⁻¹ (TrackCTwists.twist ν r) = r := by
  apply MonoidHom.ext
  intro g
  change ((ν g)⁻¹ : Kˣ).val • ((ν g : K) • r g) = r g
  rw [smul_smul,Units.inv_mul,one_smul]

-- Extract the Hecke trace directly from its local polynomial, even
-- when only the polynomial is provided by the attachment theorem.
theorem trace_from_local_factor {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (a d : K)
    (h : A.charpoly = Polynomial.X^2 - Polynomial.C a * Polynomial.X + Polynomial.C d) :
    A.trace = a := by
  rw [Matrix.charpoly_fin_two] at h
  have e := congrArg (fun p : Polynomial K => p.coeff 1) h
  simpa [Polynomial.coeff_X_pow,Polynomial.coeff_C] using e

variable {G E I : Type*} [Group G] [TopologicalSpace G] [Field E]
  [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
  {C : I → Type*} [∀ i, Field (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsTopologicalRing (C i)] [∀ i, CharZero (C i)]
  (ι : ∀ i, E →+* C i) (η : G →* Eˣ)


variable (r s : ∀ i, G →* Matrix (Fin 2) (Fin 2) (C i))

-- The eigenform attachment is an input. Bad primes may differ by place.
theorem promote_from_local_factors
    (hη : Continuous η) (i₀ : I)
    (S : I → Set G) (hS : ∀ i, Dense (DenseFrobeniusPromotion.conjugates (S i)))
    (T U : G → E)
    (hr : ∀ i g, g ∈ S i → ∀ j, j = i ∨ j = i₀ → ∃ d : C j,
      (r j g).charpoly = Polynomial.X^2 - Polynomial.C (ι j (T g)) * Polynomial.X + Polynomial.C d)
    (hs : ∀ i g, g ∈ S i → ∀ j, j = i ∨ j = i₀ → ∃ d : C j,
      (s j g).charpoly = Polynomial.X^2 - Polynomial.C (ι j (U g)) * Polynomial.X + Polynomial.C d)
    (hrt : ∀ i, Continuous (r i)) (hst : ∀ i, Continuous (s i))
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (r i))]
    [∀ i, Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep (s i))]
    (h₀ : MatchesAt ι η r s i₀) : ∀ i, MatchesAt ι η r s i := by
  refine promote_traces ι η r s hη i₀ S hS T U ?_ ?_ hrt hst h₀
  · intro i g hg
    obtain ⟨d,hd⟩ := hr i g hg i (Or.inl rfl)
    obtain ⟨d₀,hd₀⟩ := hr i g hg i₀ (Or.inr rfl)
    exact ⟨trace_from_local_factor _ _ d hd,trace_from_local_factor _ _ d₀ hd₀⟩
  · intro i g hg
    obtain ⟨d,hd⟩ := hs i g hg i (Or.inl rfl)
    obtain ⟨d₀,hd₀⟩ := hs i g hg i₀ (Or.inr rfl)
    exact ⟨trace_from_local_factor _ _ d hd,trace_from_local_factor _ _ d₀ hd₀⟩

end
end PaperIII.Advance29

namespace PaperIII.Advance29

-- A stable integral model of a scalar twist reduces entry by entry.
theorem reduce_integral_twist {R k G : Type*} [CommRing R] [Field k] [Group G]
    (red : R →+* k) (χ : G →* Rˣ) (ν : G →* kˣ)
    (M : G → Matrix (Fin 2) (Fin 2) R)
    (r : G →* Matrix (Fin 2) (Fin 2) k)
    (hχ : ∀ g, red (χ g : R) = (ν g : k)) (hr : ∀ g, (M g).map red = r g)
    (g : G) :
    ((χ g : R) • M g).map red = TrackCTwists.twist ν r g := by
  change _ = (ν g : k) • r g
  rw [← hr g]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hχ]

-- The same change of basis intertwines the twisted representations.
theorem twist_intertwiner {G K : Type*} [Group G] [Field K]
    (ν : G →* Kˣ) (r s : G →* Matrix (Fin 2) (Fin 2) K)
    (P : Matrix (Fin 2) (Fin 2) K) (h : ∀ g, P * r g = s g * P) (g : G) :
    P * TrackCTwists.twist ν r g = TrackCTwists.twist ν s g * P := by
  change P * ((ν g : K) • r g) = ((ν g : K) • s g) * P
  rw [mul_smul_comm, smul_mul_assoc, h]

end PaperIII.Advance29

namespace PaperIII.Adelic28
open NumberField MeasureTheory
noncomputable section
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

abbrev GL₂A (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] :=
  Matrix.GeneralLinearGroup (Fin 2) (AdeleRing R F)

def detClass : GL₂A R F →* IdeleClassGroup R F :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R F)).comp
    Matrix.GeneralLinearGroup.det

def twistForm (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ) (g : GL₂A R F) :=
  (η (detClass g) : ℂ) * f g

theorem inverse_twist (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ) :
    twistForm η⁻¹ (twistForm η f) = f := by
  funext g
  change ((η (detClass g))⁻¹ : ℂˣ).val * ((η (detClass g) : ℂ) * f g) = f g
  rw [← mul_assoc, Units.inv_mul, one_mul]

theorem principal_invariance (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ)
    (γ : GL₂A R F) (hγ : Matrix.GeneralLinearGroup.det γ ∈ IdeleGroup.principalSubgroup R F)
    (hf : ∀ g, f (γ*g) = f g) (g : GL₂A R F) :
    twistForm η f (γ*g) = twistForm η f g := by
  have h : detClass γ = 1 := (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup R F) (Matrix.GeneralLinearGroup.det γ)).mpr hγ
  unfold twistForm
  have e : detClass (γ*g) = detClass g := by
    rw [map_mul, h]
    exact one_mul (detClass g)
  rw [e, hf]

-- Vanishing of the constant term survives twisting on any measured
-- parametrization of the unipotent quotient.
theorem twist_constant_term {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ)
    (n : X → GL₂A R F) (hn : ∀ x, Matrix.GeneralLinearGroup.det (n x) = 1)
    (g : GL₂A R F) (hf : (∫ x, f (n x*g) ∂μ) = 0) :
    (∫ x, twistForm η f (n x*g) ∂μ) = 0 := by
  have h (x : X) : detClass (n x) = 1 := by
    unfold detClass
    rw [MonoidHom.comp_apply, hn, map_one]
  simp only [twistForm,map_mul,h,one_mul,MeasureTheory.integral_const_mul,hf,mul_zero]

-- For an unramified double coset all representatives have the same
-- determinant character. Its common value multiplies the eigenvalue.
theorem twist_hecke_sum {J : Type*} (s : Finset J) (u : J → GL₂A R F)
    (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ) (c : ℂˣ) (a : ℂ)
    (hu : ∀ i ∈ s, η (detClass (u i)) = c)
    (hf : ∀ g, ∑ i ∈ s, f (g*u i) = a * f g) (g : GL₂A R F) :
    ∑ i ∈ s, twistForm η f (g*u i) = ((c : ℂ)*a) * twistForm η f g := by
  calc
    _ = ((η (detClass g) : ℂ) * (c : ℂ)) * ∑ i ∈ s, f (g*u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold twistForm
      rw [map_mul,map_mul,hu i hi,Units.val_mul]
    _ = _ := by rw [hf]; unfold twistForm; ring

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open NumberField ArithmeticContinuityAndTwists

-- Derive the Galois identification from the two local attachments.
-- Only the unramified scalar and the linear coefficients are needed.
theorem compare_twisted_attachments {G k : Type*} [Group G] [TopologicalSpace G]
    [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (ν : G →* kˣ)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (S : Set G) (dense : Dense (DenseFrobeniusPromotion.conjugates S))
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (hν : Continuous (fun g => (ν g : k))) (a c : G → k)
    (hc : ∀ g ∈ S, (ν g : k) = c g)
    (orig : ∀ g ∈ S, ∃ d : k, (r g).charpoly =
      Polynomial.X^2 - Polynomial.C (a g) * Polynomial.X + Polynomial.C d)
    (tw : ∀ g ∈ S, ∃ d : k, (s g).charpoly =
      Polynomial.X^2 - Polynomial.C (c g * a g) * Polynomial.X + Polynomial.C d) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep (TrackCTwists.twist ν r))
      (FinalOddness.matrixRep s)) := by
  letI := twist_semisimple r ν
  refine dense_frobenius_comparison _ _ S dense h2 (continuous_twist r ν hr hν) hs ?_
  intro g hg
  obtain ⟨d,hd⟩ := orig g hg
  obtain ⟨d',hd'⟩ := tw g hg
  rw [TrackCTwists.twist_trace,hc g hg,Advance29.trace_from_local_factor _ _ _ hd,
    Advance29.trace_from_local_factor _ _ _ hd']

-- Under geometric reciprocity the idèle class of a determinant supplies
-- exactly the scalar in the eigenvalue calculation.
theorem twist_hecke_at_class {R F J : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    (s : Finset J) (u : J → GL₂A R F)
    (η : IdeleClassGroup R F →* ℂˣ) (f : GL₂A R F → ℂ) (a : ℂ)
    (π : IdeleClassGroup R F)
    (hu : ∀ i ∈ s, detClass (u i) * π⁻¹ ∈ η.ker)
    (hf : ∀ g, ∑ i ∈ s, f (g*u i) = a * f g) (g : GL₂A R F) :
    ∑ i ∈ s, twistForm η f (g*u i) = ((η π : ℂ)*a) * twistForm η f g := by
  refine twist_hecke_sum s u η f (η π) a ?_ hf g
  intro i hi
  have h : η (detClass (u i) * π⁻¹) = 1 := hu i hi
  rw [map_mul,map_inv] at h
  exact mul_inv_eq_one.mp h

end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists

-- Scalar twists commute with the actual rank-two associated graded,
-- including reducible reductions in residue characteristic two.
theorem twist_semisimplification {G k : Type*} [Group G] [Field k]
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (ν : G →* kˣ)
    (h : IsSemisimplification (matrixRep r) (matrixRep s)) :
    IsSemisimplification (matrixRep (twist ν r)) (matrixRep (twist ν s)) := by
  -- The order isomorphism was proved in a topological section. These
  -- local instances let us use its algebraic content over any field.
  letI : TopologicalSpace G := ⊥
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  let T := twistSubrepresentationOrderIso r ν
  rcases h with ⟨hi,e,he⟩ | ⟨U,hu,hq,e,he⟩
  · refine Or.inl ⟨?_,e,?_⟩
    · letI := hi
      letI : Nontrivial (Subrepresentation (matrixRep (twist ν r))) :=
        ⟨⟨T ⊥, T ⊤, fun h => bot_ne_top (T.injective h)⟩⟩
      refine ⟨fun W => ?_⟩
      obtain ⟨V,rfl⟩ := T.surjective W
      rcases eq_bot_or_eq_top V with hV | hV
      · left; rw [hV,T.map_bot]
      · right; rw [hV,T.map_top]
    · intro g v
      rw [twist_matrix_action,twist_matrix_action,map_smul,he g v]
  · refine Or.inr ⟨T U,hu,hq,e,?_⟩
    intro g v
    have hg : gradedRep (matrixRep (twist ν r)) (T U) g v =
        (ν g : k) • gradedRep (matrixRep r) U g v := by
      rcases v with ⟨x,y⟩
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective U.toSubmodule y
      apply Prod.ext
      · apply Subtype.ext
        exact twist_matrix_action r ν g x.val
      · change U.toSubmodule.mkQ (matrixRep (twist ν r) g w) =
          (ν g : k) • U.toSubmodule.mkQ (matrixRep r g w)
        rw [twist_matrix_action,map_smul]
    -- Work in the original graded space explicitly, so rewriting sees
    -- the domain of the original linear equivalence at default transparency.
    let v₀ : U.toSubmodule × ((Fin 2 → k) ⧸ U.toSubmodule) := v
    rw [hg]
    change e ((ν g : k) • gradedRep (matrixRep r) U g v₀) =
      matrixRep (twist ν s) g (e v₀)
    rw [map_smul,he g v₀,twist_matrix_action]

theorem twisted_residual_witness {G R k : Type*} [Group G] [CommRing R] [Field k]
    (red : R →+* k) (χ : G →* Rˣ) (ν : G →* kˣ)
    (M : G → Matrix (Fin 2) (Fin 2) R)
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    (hχ : ∀ g, red (χ g : R) = (ν g : k)) (hr : ∀ g, (M g).map red = r g)
    (h : IsSemisimplification (matrixRep r) (matrixRep s)) :
    ∃ r' : G →* Matrix (Fin 2) (Fin 2) k,
      (∀ g, ((χ g : R) • M g).map red = r' g) ∧
      IsSemisimplification (matrixRep r') (matrixRep (twist ν s)) :=
  ⟨twist ν r, Advance29.reduce_integral_twist red χ ν M r hχ hr,
    twist_semisimplification r s ν h⟩

end PaperIII.Adelic28

namespace PaperIII.Adelic28
open NumberField ArithmeticContinuityAndTwists
set_option maxHeartbeats 4000000

-- Identify the scalar from the two Hecke equations by evaluation at one
-- point. The coefficient field may have different complex and local embeddings.
theorem eigenvalue_of_twisted_form {R F J E : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field E] (j : E →+* ℂ) (a b c : E)
    (s : Finset J) (u : J → GL₂A R F)
    (η : IdeleClassGroup R F →* ℂˣ) (π : IdeleClassGroup R F)
    (f : GL₂A R F → ℂ) (hn : ∃ g, f g ≠ 0)
    (hu : ∀ i ∈ s, detClass (u i) * π⁻¹ ∈ η.ker)
    (hc : (η π : ℂ) = j c)
    (hf : ∀ g, ∑ i ∈ s, f (g*u i) = j a * f g)
    (ht : ∀ g, ∑ i ∈ s, twistForm η f (g*u i) = j b * twistForm η f g) :
    b = c * a := by
  obtain ⟨g,hg⟩ := hn
  have hne : twistForm η f g ≠ 0 := mul_ne_zero (Units.ne_zero _) hg
  have eq := (ht g).symm.trans (twist_hecke_at_class s u η f (j a) π hu hf g)
  apply j.injective
  rw [map_mul,← hc]
  exact mul_right_cancel₀ hne eq

theorem compare_hecke_twist {R F J E G k : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field E] [Group G] [TopologicalSpace G]
    [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (j : E →+* ℂ) (ι : E →+* k)
    (r s : G →* Matrix (Fin 2) (Fin 2) k) (ν : G →* kˣ)
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep r)]
    [Representation.IsSemisimpleRepresentation (FinalOddness.matrixRep s)]
    (S : Set G) (dense : Dense (DenseFrobeniusPromotion.conjugates S))
    (h2 : (2:k) ≠ 0) (hr : Continuous r) (hs : Continuous s)
    (hν : Continuous (fun g => (ν g : k))) (a b c : G → E)
    (T : G → Finset J) (u : G → J → GL₂A R F)
    (η : IdeleClassGroup R F →* ℂˣ) (π : G → IdeleClassGroup R F)
    (f : GL₂A R F → ℂ) (hn : ∃ x, f x ≠ 0)
    (hu : ∀ g ∈ S, ∀ i ∈ T g, detClass (u g i) * (π g)⁻¹ ∈ η.ker)
    (hc : ∀ g ∈ S, (η (π g) : ℂ) = j (c g))
    (hv : ∀ g ∈ S, (ν g : k) = ι (c g))
    (hf : ∀ g ∈ S, ∀ x, ∑ i ∈ T g, f (x*u g i) = j (a g) * f x)
    (ht : ∀ g ∈ S, ∀ x, ∑ i ∈ T g, twistForm η f (x*u g i) = j (b g) * twistForm η f x)
    (orig : ∀ g ∈ S, ∃ d : k, (r g).charpoly =
      Polynomial.X^2 - Polynomial.C (ι (a g)) * Polynomial.X + Polynomial.C d)
    (att : ∀ g ∈ S, ∃ d : k, (s g).charpoly =
      Polynomial.X^2 - Polynomial.C (ι (b g)) * Polynomial.X + Polynomial.C d) :
    Nonempty (Representation.Equiv (FinalOddness.matrixRep (TrackCTwists.twist ν r))
      (FinalOddness.matrixRep s)) := by
  refine compare_twisted_attachments r s ν S dense h2 hr hs hν
    (fun g => ι (a g)) (fun g => ι (c g)) hv orig ?_
  intro g hg
  have he := eigenvalue_of_twisted_form j (a g) (b g) (c g) (T g) (u g) η (π g)
    f hn (hu g hg) (hc g hg) (hf g hg) (ht g hg)
  obtain ⟨d,hd⟩ := att g hg
  rw [he,map_mul] at hd
  exact ⟨d,hd⟩

end PaperIII.Adelic28

namespace PaperIII.Adelic28
open NumberField
noncomputable section
set_option maxHeartbeats 4000000
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

-- The target G can be the abelianized Galois group. The finite-order
-- character is given the discrete coefficient topology.
theorem finite_hecke_pullback {G E : Type*} [Group G] [TopologicalSpace G]
    [Field E] [TopologicalSpace Eˣ] [DiscreteTopology Eˣ]
    (recip : IdeleClassGroup R F →* G) (hr : Continuous recip)
    (ν : G →* Eˣ) (hν : Continuous ν) (hf : IsOfFinOrder ν) (j : E →+* ℂ) :
    ∃ η : IdeleClassGroup R F →* ℂˣ, Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, (η x : ℂ) = j (ν (recip x) : E) := by
  let e : Eˣ →* ℂˣ := Units.map j.toMonoidHom
  let η := e.comp (ν.comp recip)
  have he : Continuous e := continuous_of_discreteTopology
  refine ⟨η,he.comp (hν.comp hr),?_,fun _ => rfl⟩
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,hn,?_⟩
  apply MonoidHom.ext
  intro x
  have hx : ν (recip x) ^ n = 1 := by
    rw [← MonoidHom.pow_apply,h,MonoidHom.one_apply]
  rw [MonoidHom.pow_apply,MonoidHom.one_apply]
  change e (ν (recip x)) ^ n = 1
  rw [← map_pow,hx,map_one]

-- No determinant congruence is needed as a separate input at an
-- unramified double coset. Both compact factors have trivial character.
theorem double_coset_scalar (η : IdeleClassGroup R F →* ℂˣ)
    (K : Subgroup (GL₂A R F)) (hK : K ≤ (η.comp (detClass (R := R) (F := F))).ker)
    (d u : GL₂A R F) (hu : ∃ a ∈ K, ∃ b ∈ K, u = a*d*b) :
    detClass u * (detClass d)⁻¹ ∈ η.ker := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hu
  have h₁ : η (detClass a) = 1 := hK ha
  have h₂ : η (detClass b) = 1 := hK hb
  change η (detClass (a*d*b) * (detClass d)⁻¹) = 1
  simp only [map_mul,map_inv,h₁,h₂,one_mul,mul_one,mul_inv_cancel]

theorem twist_double_coset_iff {J : Type*}
    (η : IdeleClassGroup R F →* ℂˣ) (K : Subgroup (GL₂A R F))
    (hK : K ≤ (η.comp (detClass (R := R) (F := F))).ker)
    (s : Finset J) (u : J → GL₂A R F) (d : GL₂A R F)
    (hu : ∀ i ∈ s, ∃ a ∈ K, ∃ b ∈ K, u i = a*d*b)
    (f : GL₂A R F → ℂ) (a : ℂ) :
    (∀ g, ∑ i ∈ s, f (g*u i) = a * f g) ↔
      (∀ g, ∑ i ∈ s, twistForm η f (g*u i) =
        ((η (detClass d) : ℂ)*a) * twistForm η f g) := by
  have hdet : ∀ i ∈ s, detClass (u i) * (detClass d)⁻¹ ∈ η.ker :=
    fun i hi => double_coset_scalar η K hK d (u i) (hu i hi)
  refine ⟨twist_hecke_at_class s u η f a (detClass d) hdet,?_⟩
  intro ht g
  have hinv : ∀ i ∈ s, detClass (u i) * (detClass d)⁻¹ ∈ (η⁻¹).ker := by
    intro i hi
    let x := detClass (u i) * (detClass d)⁻¹
    have hx : η x = 1 := hdet i hi
    change (η x)⁻¹ = 1
    rw [hx,inv_one]
  have h := twist_hecke_at_class s u η⁻¹ (twistForm η f) ((η (detClass d) : ℂ)*a)
    (detClass d) hinv ht g
  rw [inverse_twist] at h
  have cancel : ((η⁻¹) (detClass d) : ℂ) * ((η (detClass d) : ℂ)*a) = a := by
    change ((η (detClass d))⁻¹ : ℂˣ).val * ((η (detClass d) : ℂ)*a) = a
    rw [← mul_assoc,Units.inv_mul,one_mul]
  rw [cancel] at h
  exact h

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists
noncomputable section
set_option maxHeartbeats 4000000
variable {G : Type*} [Group G] {K : Type*} [Field K]

-- A finite-order scalar and its inverse both preserve the lattice.
-- No choice of a lift of the residue character is needed.
theorem integral_finite_character (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    (ν : G →* Kˣ) (hf : IsOfFinOrder ν) :
    ∃ χ : G →* Rˣ, ∀ g, algebraMap R K (χ g : R) = (ν g : K) := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hval (g : G) : ∃ b : R, algebraMap R K b = (ν g : K) := by
    have hg : ν g ^ n = 1 := by rw [← MonoidHom.pow_apply,h,MonoidHom.one_apply]
    apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn
    rw [← Units.val_pow_eq_pow_val,hg,Units.val_one]
    exact isIntegral_one
  choose b hb using hval
  have b1 : b 1 = 1 := by
    apply IsFractionRing.injective R K
    rw [hb,map_one,Units.val_one,map_one]
  have bmul (x y : G) : b (x*y) = b x * b y := by
    apply IsFractionRing.injective R K
    rw [hb,map_mul,Units.val_mul,map_mul,hb,hb]
  let χ : G →* Rˣ :=
    { toFun := fun g => ⟨b g,b g⁻¹,by rw [← bmul,mul_inv_cancel,b1],
        by rw [← bmul,inv_mul_cancel,b1]⟩
      map_one' := Units.ext b1
      map_mul' := fun x y => Units.ext (bmul x y) }
  exact ⟨χ,hb⟩

def integral_matrix_twist {R : Type*} [CommRing R] (χ : G →* Rˣ)
    (M : G →* Matrix (Fin 2) (Fin 2) R) : G →* Matrix (Fin 2) (Fin 2) R where
  toFun g := (χ g : R) • M g
  map_one' := by simp
  map_mul' g h := by
    ext i j
    simp only [map_mul,Units.val_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two]
    ring

-- The same integral matrices give the prescribed twist on the fraction
-- field and the reduction, including the reducible residual case.
theorem finite_twist_lattice {R k : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K] [Field k]
    (red : R →+* k) (ν : G →* Kˣ) (hf : IsOfFinOrder ν)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (M : G →* Matrix (Fin 2) (Fin 2) R)
    (r s : G →* Matrix (Fin 2) (Fin 2) k)
    (hM : ∀ g, (M g).map (algebraMap R K) = ρ g)
    (hr : ∀ g, (M g).map red = r g)
    (hs : IsSemisimplification (matrixRep r) (matrixRep s)) :
    ∃ (χ : G →* Rˣ) (μ : G →* kˣ) (T : G →* Matrix (Fin 2) (Fin 2) R),
      (∀ g, algebraMap R K (χ g : R) = (ν g : K)) ∧
      (∀ g, red (χ g : R) = (μ g : k)) ∧
      (∀ g, (T g).map (algebraMap R K) = twist ν ρ g) ∧
      (∀ g, (T g).map red = twist μ r g) ∧
      IsSemisimplification (matrixRep (twist μ r)) (matrixRep (twist μ s)) := by
  obtain ⟨χ,hχ⟩ := integral_finite_character R ν hf
  let μ := (Units.map red.toMonoidHom).comp χ
  have hμ : ∀ g, red (χ g : R) = (μ g : k) := fun _ => rfl
  exact ⟨χ,μ,integral_matrix_twist χ M,hχ,hμ,
    Advance29.reduce_integral_twist (algebraMap R K) χ ν M ρ hχ hM,
    Advance29.reduce_integral_twist red χ μ M r hμ hr,twist_semisimplification r s μ hs⟩

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (I : Ideal R)
  [CharP (R ⧸ I) p] [PerfectRing (R ⧸ I) p] [IsAdicComplete I R]

-- The multiplicative section is obtained from the inverse limit along Frobenius.
def residue_section : (R ⧸ I) →* R :=
  (Perfection.teichmuller p I).comp
    (Perfection.liftMonoidHom p (R ⧸ I) (R ⧸ I) (MonoidHom.id _))

theorem residue_section_spec (x : R ⧸ I) :
    Ideal.Quotient.mk I (residue_section p I x) = x := by
  unfold residue_section
  rw [MonoidHom.comp_apply,Perfection.mk_teichmuller]
  exact Perfection.coeffMonoidHom_zero_liftMonoidHom p (MonoidHom.id (R ⧸ I)) x

include p in
theorem residual_character_lift {G : Type*} [Group G] (μ : G →* (R ⧸ I)ˣ)
    (hf : IsOfFinOrder μ) :
    ∃ χ : G →* Rˣ, IsOfFinOrder χ ∧
      ∀ g, Ideal.Quotient.mk I (χ g : R) = (μ g : R ⧸ I) := by
  let t := Units.map (residue_section p I)
  refine ⟨t.comp μ,?_,fun g => residue_section_spec p I (μ g : R ⧸ I)⟩
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  apply MonoidHom.ext
  intro g
  have hg : μ g ^ n = 1 := by rw [← MonoidHom.pow_apply,h,MonoidHom.one_apply]
  rw [MonoidHom.pow_apply,MonoidHom.one_apply,MonoidHom.comp_apply,← map_pow,hg,map_one]

attribute [local instance] Ideal.Quotient.field

-- This theorem starts from a residual character and produces the finite
-- characteristic-zero twist on a given integral model.
include p in
theorem residual_twist_via_teichmuller [I.IsMaximal]
    {G K : Type*} [Group G] [Field K] [CharZero K] [Algebra R K]
    (μ : G →* (R ⧸ I)ˣ) (hf : IsOfFinOrder μ)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (M : G →* Matrix (Fin 2) (Fin 2) R)
    (r s : G →* Matrix (Fin 2) (Fin 2) (R ⧸ I))
    (hM : ∀ g, (M g).map (algebraMap R K) = ρ g)
    (hr : ∀ g, (M g).map (Ideal.Quotient.mk I) = r g)
    (hs : IsSemisimplification (matrixRep r) (matrixRep s)) :
    ∃ (χ : G →* Rˣ) (ν : G →* Kˣ) (T : G →* Matrix (Fin 2) (Fin 2) R),
      IsOfFinOrder ν ∧
      (∀ g, algebraMap R K (χ g : R) = (ν g : K)) ∧
      (∀ g, Ideal.Quotient.mk I (χ g : R) = (μ g : R ⧸ I)) ∧
      (∀ g, (T g).map (algebraMap R K) = twist ν ρ g) ∧
      (∀ g, (T g).map (Ideal.Quotient.mk I) = twist μ r g) ∧
      IsSemisimplification (matrixRep (twist μ r)) (matrixRep (twist μ s)) := by
  obtain ⟨χ,hχ,hred⟩ := residual_character_lift p I μ hf
  let e := Units.map (algebraMap R K).toMonoidHom
  let ν := e.comp χ
  have hv : ∀ g, algebraMap R K (χ g : R) = (ν g : K) := fun _ => rfl
  refine ⟨χ,ν,integral_matrix_twist χ M,?_,hv,hred,
    Advance29.reduce_integral_twist (algebraMap R K) χ ν M ρ hv hM,
    Advance29.reduce_integral_twist (Ideal.Quotient.mk I) χ μ M r hred hr,
    twist_semisimplification r s μ hs⟩
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hχ
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  apply MonoidHom.ext
  intro g
  have hg : χ g ^ n = 1 := by rw [← MonoidHom.pow_apply,h,MonoidHom.one_apply]
  rw [MonoidHom.pow_apply,MonoidHom.one_apply]
  change e (χ g) ^ n = 1
  rw [← map_pow,hg,map_one]

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists
open Manuscript20LatticeCompletion
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {G E R : Type*} [Group G] [Field E] [CommRing R] [Algebra R E]

/-- Compactness makes a single finite set of translates suffice. The
initial open span is not assumed to be stable under the representation. -/
theorem compact_orbit_lattice [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [IsTopologicalRing E]
    (ρ : Representation E G (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g => ρ g x))
    (b : Module.Basis (Fin 2) E (Fin 2 → E))
    (ho : IsOpen (Submodule.span R (Set.range b) : Set (Fin 2 → E))) :
    ∃ M : Subrepresentation (ArchiveCoefficientLattices.restrictRep (R := R) ρ),
      Submodule.IsSpanningLattice E M.toSubmodule := by
  classical
  let X := Fin 2 → E
  let W := Submodule.span R (Set.range b)
  let f : G × Fin 2 → X := fun p => ρ p.1 (b p.2)
  let U (g : G) := {h : G | ∀ i, ρ h (b i) - ρ g (b i) ∈ W}
  have hop (g : G) : IsOpen (U g) := by
    change IsOpen {h : G | ∀ i, ρ h (b i) - ρ g (b i) ∈ W}
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => ho.preimage ((hc (b i)).sub continuous_const))
  have cover : (Set.univ : Set G) ⊆ ⋃ g, U g := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g,fun i => by rw [sub_self]; exact W.zero_mem⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hop cover
  let M := Submodule.span R (Set.range f)
  have inc (g : G) (i : Fin 2) : ρ g (b i) ∈ M :=
    Submodule.subset_span ⟨(g,i),rfl⟩
  have base : Set.range b ⊆ (M : Set X) := by
    rintro _ ⟨i,rfl⟩
    simpa using inc 1 i
  let D : Set X := Set.range b ∪ f '' ((T : Set G) ×ˢ (Set.univ : Set (Fin 2)))
  have fin : D.Finite := (Set.finite_range b).union
    ((T.finite_toSet.prod (Set.finite_univ)).image f)
  have gen : Submodule.span R D = M := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x (hx | ⟨p,_,rfl⟩)
      · exact base hx
      · exact inc p.1 p.2
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨g,i⟩,rfl⟩
      obtain ⟨t,ht,hu⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ g))
      have sub : W ≤ Submodule.span R D := Submodule.span_mono Set.subset_union_left
      have first : ρ g (b i) - ρ t (b i) ∈ Submodule.span R D := sub (hu i)
      have second : ρ t (b i) ∈ Submodule.span R D :=
        Submodule.subset_span (Or.inr ⟨(t,i),⟨ht,Set.mem_univ i⟩,rfl⟩)
      have both := (Submodule.span R D).add_mem first second
      rw [sub_add_cancel] at both
      exact both
  let r := ArchiveCoefficientLattices.restrictRep (R := R) ρ
  have stable (g : G) : M ≤ M.comap (r g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,i⟩,rfl⟩
    change ρ g (ρ h (b i)) ∈ M
    have z := inc (g*h) i
    rw [map_mul] at z
    exact z
  let N : Subrepresentation r :=
    { toSubmodule := M
      apply_mem_toSubmodule := fun g _ hx => stable g hx }
  refine ⟨N,⟨?_,?_⟩⟩
  · change M.FG
    rw [← gen]
    exact Submodule.fg_span fin
  · exact top_unique (b.span_eq.symm.le.trans (Submodule.span_mono base))

/-- Construct integral, residual, and semisimplified matrices from a
compact representation, then twist all three using the same lattice. -/
theorem compact_integral_twist [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [IsTopologicalRing E]
    [IsDomain R] [IsPrincipalIdealRing R] [IsIntegrallyClosed R]
    [IsFractionRing R E] [Module.IsTorsionFree R E]
    {k : Type*} [Field k] (red : R →+* k)
    (ρ : Representation E G (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g => ρ g x))
    (b : Module.Basis (Fin 2) E (Fin 2 → E))
    (ho : IsOpen (Submodule.span R (Set.range b) : Set (Fin 2 → E)))
    (ν : G →* Eˣ) (hf : IsOfFinOrder ν) :
    ∃ (c : Module.Basis (Fin 2) E (Fin 2 → E)) (χ : G →* Rˣ) (μ : G →* kˣ)
      (M T : G →* Matrix (Fin 2) (Fin 2) R) (r s : G →* Matrix (Fin 2) (Fin 2) k),
      (∀ g, (M g).map (algebraMap R E) = LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (M g).map red = r g) ∧
      (∀ g, algebraMap R E (χ g : R) = (ν g : E)) ∧
      (∀ g, red (χ g : R) = (μ g : k)) ∧
      (∀ g, (T g).map (algebraMap R E) = (ν g : E) • LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (T g).map red = twist μ r g) ∧
      IsSemisimplification (matrixRep r) (matrixRep s) ∧
      Representation.IsSemisimpleRepresentation (matrixRep s) ∧
      IsSemisimplification (matrixRep (twist μ r)) (matrixRep (twist μ s)) := by
  obtain ⟨N,hN⟩ := compact_orbit_lattice (R := R) ρ hc b ho
  letI : Submodule.IsSpanningLattice E N.toSubmodule := hN
  let c := rationalBasis N.toSubmodule
  let M := stableIntegralMatrix ρ N
  let q := StableLatticeAssembly.basisMatrix c ρ
  let r := StableLatticeAssembly.integralScalarExtension red M
  have hM (g : G) : (M g).map (algebraMap R E) = q g := stableIntegralMatrix_realizes ρ N g
  have hr (g : G) : (M g).map red = r g := rfl
  obtain ⟨s,hs,hss⟩ := residual_matrix_semisimplification_exists r
  obtain ⟨χ,μ,T,hχ,hμ,hT,ht,hsem⟩ := finite_twist_lattice red ν hf q M r s hM hr hs
  exact ⟨c,χ,μ,M,T,r,s,hM,hr,hχ,hμ,hT,ht,hs,hss,hsem⟩

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists
noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
variable {G E R : Type*} [Group G] [Field E] [CommRing R] [Algebra R E]

theorem standard_span_open [TopologicalSpace E] [IsTopologicalRing E]
    (hR : IsOpen (Set.range (algebraMap R E))) :
    IsOpen (Submodule.span R (Set.range (Pi.basisFun E (Fin 2))) : Set (Fin 2 → E)) := by
  let b := Pi.basisFun E (Fin 2)
  let M := Submodule.span R (Set.range b)
  let W := {x : Fin 2 → E | ∀ i, x i ∈ Set.range (algebraMap R E)}
  have ho : IsOpen W := by
    unfold W
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => hR.preimage (continuous_apply i))
  have h0 : (0 : Fin 2 → E) ∈ W := fun _ => ⟨0,map_zero _⟩
  apply M.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  refine Filter.mem_of_superset (ho.mem_nhds h0) ?_
  intro x hx
  change x ∈ M
  rw [← b.sum_repr x]
  apply M.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hx i
  have h : b.repr x i = algebraMap R E a :=
    (Pi.basisFun_repr E (Fin 2) x i).trans ha.symm
  rw [h,IsScalarTower.algebraMap_smul]
  exact M.smul_mem a (Submodule.subset_span ⟨i,rfl⟩)

/-- With open coefficient integers no lattice or choice of integral
basis is required as input. -/
theorem twist_over_open_integers [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [IsTopologicalRing E]
    [IsDomain R] [IsPrincipalIdealRing R] [IsIntegrallyClosed R]
    [IsFractionRing R E] [Module.IsTorsionFree R E]
    {k : Type*} [Field k] (red : R →+* k)
    (ρ : Representation E G (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g => ρ g x))
    (hR : IsOpen (Set.range (algebraMap R E)))
    (ν : G →* Eˣ) (hf : IsOfFinOrder ν) :
    ∃ (c : Module.Basis (Fin 2) E (Fin 2 → E)) (χ : G →* Rˣ) (μ : G →* kˣ)
      (M T : G →* Matrix (Fin 2) (Fin 2) R) (r s : G →* Matrix (Fin 2) (Fin 2) k),
      (∀ g, (M g).map (algebraMap R E) = LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (M g).map red = r g) ∧
      (∀ g, algebraMap R E (χ g : R) = (ν g : E)) ∧
      (∀ g, red (χ g : R) = (μ g : k)) ∧
      (∀ g, (T g).map (algebraMap R E) = (ν g : E) • LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (T g).map red = twist μ r g) ∧
      IsSemisimplification (matrixRep r) (matrixRep s) ∧
      Representation.IsSemisimpleRepresentation (matrixRep s) ∧
      IsSemisimplification (matrixRep (twist μ r)) (matrixRep (twist μ s)) := by
  exact compact_integral_twist red ρ hc (Pi.basisFun E (Fin 2)) (standard_span_open hR) ν hf

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open RankTwoSemisimplification ArithmeticContinuityAndTwists FinalOddness TrackCTwists
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Ideal.Quotient.field
variable {G E R : Type*} [Group G] [Field E] [CommRing R] [Algebra R E]

/-- Lift a continuous residual character and construct the common lattice
and both reductions. The lift has exactly the original kernel, so no
additional inertia is introduced at any place. -/
theorem continuous_residual_twist [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace E] [IsTopologicalRing E]
    [IsDomain R] [IsPrincipalIdealRing R] [IsIntegrallyClosed R]
    [IsFractionRing R E] [Module.IsTorsionFree R E]
    [CharZero E] (p : ℕ) [Fact p.Prime] (I : Ideal R) [I.IsMaximal]
    [CharP (R ⧸ I) p] [PerfectRing (R ⧸ I) p] [IsAdicComplete I R]
    [Finite (R ⧸ I)] [TopologicalSpace (R ⧸ I)ˣ] [DiscreteTopology (R ⧸ I)ˣ]
    (ρ : Representation E G (Fin 2 → E))
    (hc : ∀ x, Continuous (fun g => ρ g x))
    (hR : IsOpen (Set.range (algebraMap R E)))
    (μ : G →* (R ⧸ I)ˣ) (hcμ : Continuous μ) :
    ∃ (c : Module.Basis (Fin 2) E (Fin 2 → E)) (χ : G →* Rˣ) (ν : G →* Eˣ)
      (M T : G →* Matrix (Fin 2) (Fin 2) R) (r s : G →* Matrix (Fin 2) (Fin 2) (R ⧸ I)),
      Continuous ν ∧ IsOfFinOrder ν ∧ ν.ker = μ.ker ∧
      (∀ g, (M g).map (algebraMap R E) = LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (M g).map (Ideal.Quotient.mk I) = r g) ∧
      (∀ g, algebraMap R E (χ g : R) = (ν g : E)) ∧
      (∀ g, (Ideal.Quotient.mk I) (χ g : R) = (μ g : (R ⧸ I))) ∧
      (∀ g, (T g).map (algebraMap R E) = (ν g : E) • LinearMap.toMatrix c c (ρ g)) ∧
      (∀ g, (T g).map (Ideal.Quotient.mk I) = twist μ r g) ∧
      IsSemisimplification (matrixRep r) (matrixRep s) ∧
      Representation.IsSemisimpleRepresentation (matrixRep s) ∧
      IsSemisimplification (matrixRep (twist μ r)) (matrixRep (twist μ s)) := by
  classical
  letI := Fintype.ofFinite (R ⧸ I)
  let t := Units.map (residue_section p I)
  let e := Units.map (algebraMap R E).toMonoidHom
  let ν := (e.comp t).comp μ
  have hν : Continuous ν := (continuous_of_discreteTopology (f := (e.comp t))).comp hcμ
  have hf : IsOfFinOrder ν := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card (R ⧸ I)ˣ,Fintype.card_pos,?_⟩
    apply MonoidHom.ext
    intro g
    rw [MonoidHom.pow_apply,MonoidHom.one_apply]
    change (e.comp t) (μ g) ^ Fintype.card (R ⧸ I)ˣ = 1
    rw [← map_pow,pow_card_eq_one,map_one]
  obtain ⟨c,χ,μ',M,T,r,s,hM,hr,hχ,hμ,hT,hred,hs,hss,ht⟩ :=
    twist_over_open_integers (Ideal.Quotient.mk I) ρ hc hR ν hf
  have h : μ' = μ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    have he : (χ g : R) = residue_section p I (μ g : R ⧸ I) :=
      IsFractionRing.injective R E (hχ g)
    exact (hμ g).symm.trans ((congrArg (Ideal.Quotient.mk I) he).trans
      (residue_section_spec p I _))
  subst μ'
  refine ⟨c,χ,ν,M,T,r,s,hν,hf,?_,hM,hr,hχ,hμ,hT,hred,hs,hss,ht⟩
  ext g
  change ν g = 1 ↔ μ g = 1
  constructor
  · intro hg
    have he : (χ g : R) = 1 := IsFractionRing.injective R E
      ((hχ g).trans ((congrArg Units.val hg).trans (map_one (algebraMap R E)).symm))
    apply Units.ext
    rw [← hμ g,he,map_one,Units.val_one]
  · intro hg
    change (e.comp t) (μ g) = 1
    rw [hg,map_one]

end
end PaperIII.Adelic28

namespace PaperIII.Adelic28
open NumberField MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]

/-- For a continuous finite-order twist the determinant character has
open kernel on the adelic general linear group. -/
theorem open_twist_kernel (η : IdeleClassGroup R F →* ℂˣ)
    (hc : Continuous η) (hf : IsOfFinOrder η) :
    IsOpen ((η.comp (detClass (R := R) (F := F))).ker : Set (GL₂A R F)) := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  letI : NeZero n := ⟨hn.ne'⟩
  let S := (rootsOfUnity n ℂ : Set ℂˣ) \ {1}
  letI : Finite ↥(rootsOfUnity n ℂ : Set ℂˣ) := inferInstanceAs (Finite (rootsOfUnity n ℂ))
  have hs : S.Finite := (Set.toFinite (rootsOfUnity n ℂ : Set ℂˣ)).sdiff
  have hd : Continuous (detClass (R := R) (F := F)) :=
    QuotientGroup.continuous_mk.comp Matrix.GeneralLinearGroup.continuous_det
  have he : ((η.comp (detClass (R := R) (F := F))).ker : Set (GL₂A R F)) =
      (fun g => η (detClass g)) ⁻¹' Sᶜ := by
    ext g
    have hg : η (detClass g) ∈ rootsOfUnity n ℂ := by
      rw [mem_rootsOfUnity,← MonoidHom.pow_apply,h,MonoidHom.one_apply]
    change η (detClass g) = 1 ↔ ¬ (η (detClass g) ∈ rootsOfUnity n ℂ ∧ η (detClass g) ≠ 1)
    simp [hg]
  rw [he]
  exact hs.isClosed.isOpen_compl.preimage (hc.comp hd)

/-- Refine any compact level inside the character kernel. Openness is
relative to the old level, which need not be open at infinity. Every
Hecke relation at the refined level is transported in both directions. -/
theorem compact_level_twist (η : IdeleClassGroup R F →* ℂˣ)
    (hc : Continuous η) (hf : IsOfFinOrder η)
    (K : Subgroup (GL₂A R F)) (hk : IsCompact (K : Set (GL₂A R F)))
    (f : GL₂A R F → ℂ) (hne : f ≠ 0)
    (hinv : ∀ k ∈ K, ∀ g, f (g*k) = f g) :
    ∃ H : Subgroup (GL₂A R F), H ≤ K ∧ IsCompact (H : Set (GL₂A R F)) ∧
      IsOpen (K.subtype ⁻¹' (H : Set (GL₂A R F))) ∧
      twistForm η f ≠ 0 ∧
      (∀ k ∈ H, ∀ g, twistForm η f (g*k) = twistForm η f g) ∧
      ∀ (m : ℕ) (u : Fin m → GL₂A R F) (d : GL₂A R F) (a : ℂ),
        (∀ i, ∃ x ∈ H, ∃ y ∈ H, u i = x*d*y) →
        ((∀ g, ∑ i, f (g*u i) = a * f g) ↔
         (∀ g, ∑ i, twistForm η f (g*u i) =
           ((η (detClass d) : ℂ)*a) * twistForm η f g)) := by
  let N := (η.comp (detClass (R := R) (F := F))).ker
  have ho : IsOpen (N : Set (GL₂A R F)) := open_twist_kernel η hc hf
  refine ⟨K ⊓ N,inf_le_left,hk.inter_right (N.isClosed_of_isOpen ho),?_,?_,?_,?_⟩
  · have he : K.subtype ⁻¹' ((K ⊓ N : Subgroup (GL₂A R F)) : Set (GL₂A R F)) =
        K.subtype ⁻¹' (N : Set (GL₂A R F)) := by
      ext k
      exact and_iff_right k.property
    rw [he]
    exact ho.preimage continuous_subtype_val
  · intro hz
    apply hne
    rw [← inverse_twist η f,hz]
    funext g
    exact mul_zero _
  · intro k hk' g
    have he : η (detClass k) = 1 := hk'.2
    simp only [twistForm,map_mul,he,mul_one,hinv k hk'.1]
  · intro m u d a hu
    exact twist_double_coset_iff η (K ⊓ N) inf_le_right Finset.univ u d (fun i _ => hu i) f a

end
end PaperIII.Adelic28
