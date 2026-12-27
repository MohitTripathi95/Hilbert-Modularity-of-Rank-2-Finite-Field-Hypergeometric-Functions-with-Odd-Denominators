import Mathlib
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
  have h₂ : f g ^ Fintype.card H = 1 := pow_card_eq_one
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rw [hc.gcd_eq_one] at hd
  have h := pow_orderOf_eq_one (f g)
  rwa [Nat.eq_one_of_dvd_one hd,pow_one] at h

end PaperIII.Compatible24

namespace PaperIII.Effective21
open Module TensorProduct
noncomputable section

variable {K E V W : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [Module E W] [IsScalarTower K E W]
  {j : V →ₗ[K] W}

-- The scalar extension of the dual intertwines the contragredient actions.
theorem dual_extension_equivariant (h : IsBaseChange E j)
    (σ : V ≃ₗ[K] V) (τ : W ≃ₗ[E] W) (compat : ∀ v, τ (j v) = j (σ v))
    (a : E) (f : Dual K V) (v : V) :
    h.toDualBaseChange (a ⊗ₜ[K] (f.comp σ.symm.toLinearMap)) (j v) =
      h.toDualBaseChange (a ⊗ₜ[K] f) (τ.symm (j v)) := by
  have hi : τ.symm (j v) = j (σ.symm v) := by
    apply τ.injective
    rw [τ.apply_symm_apply, compat, σ.apply_symm_apply]
  rw [hi, h.toDualBaseChange_tmul, h.toDualBaseChange_tmul]
  rfl

-- An eigenfunctional on the Tate side has reciprocal multiplier on the dual.
theorem dual_multiplier (σ : V ≃ₗ[K] V) (f : Dual K V) (c : Kˣ)
    (hf : ∀ v, f (σ v) = (c : K) * f v) :
    f.comp σ.symm.toLinearMap = ((c⁻¹ : Kˣ) : K) • f := by
  apply LinearMap.ext
  intro v
  change f (σ.symm v) = ((c⁻¹ : Kˣ) : K) * f v
  have hv := hf (σ.symm v)
  rw [σ.apply_symm_apply] at hv
  conv_rhs => rw [hv, ← mul_assoc, Units.inv_mul, one_mul]

theorem dual_weight (σ : V ≃ₗ[K] V) (f : Dual K V) (ε : Kˣ) (w : ℤ)
    (hf : ∀ v, f (σ v) = ((ε ^ w : Kˣ) : K) * f v) :
    f.comp σ.symm.toLinearMap = ((ε ^ (-w) : Kˣ) : K) • f := by
  rw [zpow_neg]
  exact dual_multiplier σ f (ε ^ w) hf

end
end PaperIII.Effective21

namespace PaperIII.RankOne23
open NumberField
noncomputable section

-- Finiteness from compact representatives modulo the kernel. This also
-- applies to the full idèle class group, which need not be compact.
theorem finite_values_of_open_kernel {I D : Type*} [Group I] [Group D]
    [TopologicalSpace I] [IsTopologicalGroup I] (χ : I →* D)
    (ho : IsOpen (χ.ker : Set I)) (C : Set I) (hc : IsCompact C)
    (hrep : ∀ x : I, ∃ y ∈ C, x * y⁻¹ ∈ χ.ker) :
    (Set.range χ).Finite := by
  classical
  let U := fun y : I => (fun x : I => x * y⁻¹) ⁻¹' (χ.ker : Set I)
  have hu (y : I) : IsOpen (U y) := ho.preimage (continuous_id.mul continuous_const)
  have cover : C ⊆ ⋃ y, U y := by
    intro x _
    apply Set.mem_iUnion.mpr
    exact ⟨x, show x * x⁻¹ ∈ χ.ker by rw [mul_inv_cancel]; exact χ.ker.one_mem⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hu cover
  apply (s.finite_toSet.image χ).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,hxy⟩ := hrep x
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (hs hy)
  have eq (a b : I) (h : a*b⁻¹ ∈ χ.ker) : χ a = χ b := by
    change χ (a*b⁻¹) = 1 at h
    rw [map_mul,map_inv] at h
    exact mul_inv_eq_one.mp h
  exact ⟨z,hz,((eq x y hxy).trans (eq y z hyz)).symm⟩

-- A continuous character on the abelian Galois group is determined
-- by its values on the dense image of geometric reciprocity.
theorem finite_idele_pullback {R F G D : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommGroup G] [TopologicalSpace G] [CommGroup D] [TopologicalSpace D] [T2Space D]
    (recip : IdeleClassGroup R F →* G) (hd : DenseRange recip)
    (χ : G →* D) (hχ : Continuous χ)
    (ho : IsOpen ((χ.comp recip).ker : Set (IdeleClassGroup R F)))
    (C : Set (IdeleClassGroup R F)) (hc : IsCompact C)
    (hrep : ∀ x, ∃ y ∈ C, x*y⁻¹ ∈ (χ.comp recip).ker) :
    ∃ η : IdeleClassGroup R F →* D, (∀ x, η x = χ (recip x)) ∧
      (Set.range η).Finite ∧ (Set.range χ).Finite := by
  let η := χ.comp recip
  have hfin : (Set.range η).Finite := finite_values_of_open_kernel η ho C hc hrep
  refine ⟨η,fun _ => rfl,hfin,hfin.subset ?_⟩
  rintro _ ⟨g,rfl⟩
  exact hd.induction_on (p := fun g => χ g ∈ Set.range η) g
    (hfin.isClosed.preimage hχ) (fun x => ⟨x,rfl⟩)

end
end PaperIII.RankOne23
