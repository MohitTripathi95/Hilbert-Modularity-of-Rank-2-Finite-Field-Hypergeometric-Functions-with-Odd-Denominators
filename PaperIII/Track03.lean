import PaperIII.TrackDRankOne
import PaperIII.ArchivePrimitiveProjectors
import PaperIII.Manuscript14Normalization
import PaperIII.FinalOddness

-- Compatible systems | 2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.11, 2.12
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

namespace PaperIII.Compatible24
open ArchivePrimitiveProjectors

-- Lemma 2.3. On a subgroup where reciprocity is locally algebraic,
-- all labelled weights zero force triviality on the entire subgroup.
theorem zero_weights_on_units {I U L : Type*} [Fintype I] [Group U] [Field L]
    (χ : U →* Lˣ) (τ : I → U → Lˣ) (w : I → ℤ)
    (loc : ∀ u, χ u = ∏ i, τ i u ^ (- w i)) (hw : ∀ i, w i = 0) :
    χ = 1 := by
  apply MonoidHom.ext
  intro u
  rw [loc]
  simp [hw]

-- The reciprocity factorization is a genuine external input. Once it
-- is available for epsilon times determinant, this gives a uniform exponent.
theorem corrected_det_order {G C L : Type*} [Group G] [Group C] [Fintype C] [Field L]
    (eps det : G →* Lˣ) (recip : G →* C) (ray : C →* Lˣ)
    (factor : ∀ g, eps g * det g = ray (recip g)) :
    (eps * det) ^ Fintype.card C = 1 ∧
    (Set.range (fun g => ((eps * det) g : L))).Finite := by
  have h : (eps * det) ^ Fintype.card C = 1 := by
    apply MonoidHom.ext
    intro g
    change (eps g * det g) ^ Fintype.card C = 1
    rw [factor, ← map_pow, pow_card_eq_one, map_one]
  exact ⟨h, TrackDRankOne.bounded_exponent_finite_values _ _ Fintype.card_pos h⟩

-- Lemma 2.5. The normalized projector splits an integral lattice
-- if its scalar coefficients belong to the coefficient ring.
theorem lattice_projector_split {L R G V : Type*} [Field L] [CommRing R] [Algebra R L]
    [CommGroup G] [Fintype G] [AddCommGroup V] [Module L V] [Module R V]
    [IsScalarTower R L V] (T : Submodule R V)
    (χ : G →* Lˣ) (ρ : Representation L G V)
    (hn : (Fintype.card G : L) ≠ 0)
    (integral : ∀ g, ∃ r : R, algebraMap R L r =
      (Fintype.card G : L)⁻¹ * (χ g : L)⁻¹)
    (stable : ∀ g, ∀ x ∈ T, ρ g x ∈ T) (x : V) (hx : x ∈ T) :
    let P := characterProjector χ ρ
    P x ∈ T ∧ P (P x) = P x ∧ x - P x ∈ T ∧ P (x - P x) = 0 := by
  let P := characterProjector χ ρ
  have h : P x ∈ T := by
    simp only [P,characterProjector,LinearMap.smul_apply,LinearMap.sum_apply,
      Finset.smul_sum,smul_smul]
    apply T.sum_mem
    intro g _
    obtain ⟨r,hr⟩ := integral g
    rw [← hr, IsScalarTower.algebraMap_smul]
    exact T.smul_mem r (stable g x hx)
  have eq : P (P x) = P x :=
    DFunLike.congr_fun (projector_idempotent χ ρ hn) x
  exact ⟨h,eq,T.sub_mem hx h,by change P (x - P x) = 0; rw [map_sub,eq,sub_self]⟩

-- Normalization for the symmetric datum, where the lower pair is trivial.
open scoped Classical in
noncomputable def jacobiPower (q : ℕ) (u v : ℚ) : ℕ :=
  q ^ (if u ∉ Set.range (Int.cast : ℤ → ℚ) ∧ v ∉ Set.range (Int.cast : ℤ → ℚ)
    then 1 else 0 : ℕ)

theorem symmetric_jacobi (q : ℕ) (u : ℚ) (z : ℤ) : jacobiPower q u z = 1 := by
  have hz : (z : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := ⟨z,rfl⟩
  simp [jacobiPower,hz]

end PaperIII.Compatible24

namespace PaperIII.Compatible24
open ArchivePrimitiveProjectors

-- A tame integral character takes values in coefficient units.
-- When the group order is invertible in the coefficient ring, its
-- projector coefficients are integral, by construction rather than
-- by a separate existential integrality hypothesis.
theorem lattice_projector_split_of_unit_order
    {L R G V : Type*} [Field L] [CommRing R] [Algebra R L]
    [CommGroup G] [Fintype G] [AddCommGroup V] [Module L V] [Module R V]
    [IsScalarTower R L V] (T : Submodule R V)
    (χ : G →* Lˣ) (χR : G →* Rˣ)
    (hχ : ∀ g, algebraMap R L (χR g : R) = (χ g : L))
    (ρ : Representation L G V) (hn : (Fintype.card G : L) ≠ 0)
    (r : R) (hr : r * (Fintype.card G : R) = 1)
    (stable : ∀ g, ∀ x ∈ T, ρ g x ∈ T) (x : V) (hx : x ∈ T) :
    let P := characterProjector χ ρ
    P x ∈ T ∧ P (P x) = P x ∧ x - P x ∈ T ∧ P (x - P x) = 0 := by
  have hnr : algebraMap R L r * (Fintype.card G : L) = 1 := by
    simpa only [map_mul,map_natCast,map_one] using congrArg (algebraMap R L) hr
  have hi : algebraMap R L r = (Fintype.card G : L)⁻¹ := by
    apply mul_right_cancel₀ hn
    rw [hnr,inv_mul_cancel₀ hn]
  apply lattice_projector_split T χ ρ hn _ stable x hx
  intro g
  have hgi : algebraMap R L (↑((χR g)⁻¹) : R) = (χ g : L)⁻¹ := by
    apply mul_right_cancel₀ (Units.ne_zero (χ g))
    rw [inv_mul_cancel₀ (Units.ne_zero (χ g)), ← hχ g, ← map_mul]
    simp
  refine ⟨r * (↑((χR g)⁻¹) : R),?_⟩
  rw [map_mul,hi,hgi]

end PaperIII.Compatible24

namespace PaperIII.Compatible24

theorem jacobi_nontrivial_pair (q : ℕ) (u v : ℚ)
    (hu : u ∉ Set.range (Int.cast : ℤ → ℚ))
    (hv : v ∉ Set.range (Int.cast : ℤ → ℚ)) :
    jacobiPower q u v = q := by
  simp [jacobiPower, hu, hv]

theorem jacobi_trivial_first (q : ℕ) (v : ℚ) (z : ℤ) :
    jacobiPower q z v = 1 := by
  have hz : (z : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := ⟨z,rfl⟩
  simp [jacobiPower, hz]

-- The finite quotient is supplied by reciprocity. Construct its character
-- directly from the kernel containment, without assuming a factorization.
theorem ray_character_of_kernel {G C L : Type*} [Group G] [Group C] [Fintype C] [Field L]
    (χ : G →* Lˣ) (q : G →* C) (hs : Function.Surjective q)
    (hk : ∀ g, q g = 1 → χ g = 1) :
    ∃ ψ : C →* Lˣ, ψ.comp q = χ ∧ ψ ^ Fintype.card C = 1 ∧
      χ ^ Fintype.card C = 1 := by
  choose s h using hs
  have same (x y : G) (e : q x = q y) : χ x = χ y := by
    have a := hk (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
    rw [map_mul,map_inv] at a
    exact mul_inv_eq_one.mp a
  let ψ : C →* Lˣ :=
    { toFun := fun c => χ (s c)
      map_one' := hk _ (h 1)
      map_mul' := fun a b => by
        rw [← map_mul]
        exact same _ _ (by rw [h,map_mul,h,h]) }
  have he (g : G) : ψ (q g) = χ g := same _ _ (h (q g))
  have hp (c : C) : ψ c ^ Fintype.card C = 1 := by
    rw [← map_pow,pow_card_eq_one,map_one]
  refine ⟨ψ,MonoidHom.ext he,?_,?_⟩
  · apply MonoidHom.ext
    intro c
    exact hp c
  · apply MonoidHom.ext
    intro g
    change χ g ^ Fintype.card C = 1
    rw [← he g]
    exact hp _

-- The image of a common open subgroup in two finite quotients of
-- relatively prime orders is trivial.
theorem coprime_local_image {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H)
    (hc : Nat.Coprime (Fintype.card G) (Fintype.card H)) (g : G) : f g = 1 := by
  have h₁ : f g ^ Fintype.card G = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
  have h₂ : f g ^ Fintype.card H = 1 := pow_card_eq_one _
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rw [hc.gcd_eq_one] at hd
  have h := pow_orderOf_eq_one (f g)
  rwa [Nat.eq_one_of_dvd_one hd,pow_one] at h

end PaperIII.Compatible24
