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
