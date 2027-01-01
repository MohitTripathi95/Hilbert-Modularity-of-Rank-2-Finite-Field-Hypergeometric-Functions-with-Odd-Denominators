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

namespace PaperIII.RankOne23
open IsLocalRing

-- Geometric sums detect the two different residue characteristics.
theorem residue_geom {R : Type*} [CommRing R] [IsLocalRing R]
    (x : R) (hx : x-1 ∈ maximalIdeal R) (n : ℕ) :
    residue R (∑ i ∈ Finset.range n, x^i) = n := by
  have h := (residue_eq_zero_iff _).mpr hx
  rw [map_sub,map_one,sub_eq_zero] at h
  simp [map_sum,map_pow,h]

theorem principal_powers {R : Type*} [CommRing R] [IsLocalRing R]
    (p : ℕ) (hp : (p : ResidueField R) = 0)
    (x : R) (hx : x-1 ∈ maximalIdeal R) (n : ℕ) :
    x^(p^n)-1 ∈ maximalIdeal R ^ (n+1) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hu : x^(p^n)-1 ∈ maximalIdeal R := Ideal.pow_le_self (by omega) ih
    have hz : (∑ i ∈ Finset.range p, (x^(p^n))^i) ∈ maximalIdeal R :=
      (residue_eq_zero_iff _).mp ((residue_geom _ hu p).trans hp)
    rw [pow_succ p n, pow_mul, ← geom_sum_mul, pow_succ' (maximalIdeal R) (n+1)]
    exact Ideal.mul_mem_mul hz ih

-- Removing a power prime to the residue characteristic loses no precision.
theorem remove_unit_power {S : Type*} [CommRing S] [IsLocalRing S]
    (x : S) (hx : x-1 ∈ maximalIdeal S) (d : ℕ) (hd : (d : ResidueField S) ≠ 0)
    (I : Ideal S) (h : x^d-1 ∈ I) : x-1 ∈ I := by
  have hu : IsUnit (∑ i ∈ Finset.range d, x^i) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [residue_geom _ hx]; exact hd)
  obtain ⟨u,hu⟩ := hu
  rw [← geom_sum_mul, ← hu] at h
  have hh := I.mul_mem_left ((u⁻¹ : Sˣ) : S) h
  rwa [← mul_assoc, Units.inv_mul,one_mul] at hh

-- Continuity at 1 in the ideal-adic bases implies a principal kernel away
-- from ℓ. No bounded-exponent or finite-image assumption on χ is needed.
theorem away_principal_kernel {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (χ : Rˣ →* Sˣ)
    (p : ℕ) (hp : (p : ResidueField R) = 0) (hp' : (p : ResidueField S) ≠ 0)
    (sep : ∀ z : S, (∀ n : ℕ, z ∈ maximalIdeal S ^ n) → z = 0)
    (cont : ∀ n : ℕ, ∃ m : ℕ, ∀ u : Rˣ, (u:R)-1 ∈ maximalIdeal R ^ m →
      (χ u:S)-1 ∈ maximalIdeal S ^ n) :
    ∃ m : ℕ, ∀ u : Rˣ, (u:R)-1 ∈ maximalIdeal R ^ m → χ u = 1 := by
  obtain ⟨k,hk⟩ := cont 1
  refine ⟨k+1,fun u hu => ?_⟩
  have hu₁ : (u:R)-1 ∈ maximalIdeal R := Ideal.pow_le_self (by omega) hu
  have hu₂ := hk u (Ideal.pow_le_pow_right (by omega : k ≤ k+1) hu)
  rw [pow_one] at hu₂
  apply Units.ext
  change (χ u : S) = 1
  apply sub_eq_zero.mp
  apply sep
  intro n
  obtain ⟨m,hm⟩ := cont n
  have h := principal_powers p hp (u:R) hu₁ m
  have he : ((u^(p^m) : Rˣ) : R)-1 ∈ maximalIdeal R ^ m := by
    rw [Units.val_pow_eq_pow_val]
    exact Ideal.pow_le_pow_right (by omega : m ≤ m+1) h
  have h' := hm _ he
  rw [map_pow, Units.val_pow_eq_pow_val] at h'
  exact remove_unit_power _ hu₂ (p^m) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp') _ h'

end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField Polynomial
noncomputable section

-- Convert the actual L-valued character into a continuous complex
-- character, embedding only the relative algebraic closure of Q in L.
theorem finite_complex_character {I L : Type*} [Group I] [TopologicalSpace I]
    [IsTopologicalGroup I] [Field L] [CharZero L]
    (χ : I →* Lˣ) (ho : IsOpen (χ.ker : Set I)) (hf : (Set.range χ).Finite) :
    ∃ (η : I →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (χ x : L) ∧ ι a = (η x : ℂ) := by
  classical
  have hr : (χ.range : Set Lˣ).Finite := hf
  letI : Fintype χ.range := hr.fintype
  let n := Fintype.card χ.range
  have hn : 0 < n := Fintype.card_pos
  have hp (x : I) : (χ x : L)^n = 1 := by
    let y : χ.range := ⟨χ x,x,rfl⟩
    have h : y ^ n = 1 := pow_card_eq_one
    have h' : χ x ^ n = 1 := congrArg (fun u : χ.range => (u : Lˣ)) h
    rw [← Units.val_pow_eq_pow_val,h',Units.val_one]
  have ha (x : I) : (χ x : L) ∈ algebraicClosure ℚ L := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨X^n-C (1:ℚ),X_pow_sub_C_ne_zero hn 1,?_⟩
    simp [hp]
  let b (x : I) : algebraicClosure ℚ L := ⟨χ x,ha x⟩
  let ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have bmul (x y : I) : b (x*y) = b x * b y := by
    apply Subtype.ext
    change (χ (x*y) : L) = (χ x : L) * (χ y : L)
    rw [map_mul,Units.val_mul]
  have b1 : b 1 = 1 := by
    apply Subtype.ext
    change (χ 1 : L) = 1
    rw [map_one,Units.val_one]
  let η : I →* ℂˣ :=
    { toFun := fun x => ⟨ι (b x),ι (b x⁻¹),by rw [← map_mul,← bmul,mul_inv_cancel,b1,map_one],
        by rw [← map_mul,← bmul,inv_mul_cancel,b1,map_one]⟩
      map_one' := Units.ext (show ι (b 1) = 1 by rw [b1,map_one])
      map_mul' := fun x y => Units.ext (show ι (b (x*y)) = ι (b x) * ι (b y) by
        rw [bmul,map_mul]) }
  refine ⟨η,ι,?_,?_,fun x => ⟨b x,rfl,rfl⟩⟩
  · rw [continuous_def]
    intro V _
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun y : I => y*x⁻¹) ⁻¹' (χ.ker : Set I),?_,
      ho.preimage (continuous_id.mul continuous_const),?_⟩
    · intro y hy
      change χ (y*x⁻¹) = 1 at hy
      rw [map_mul,map_inv] at hy
      have he : b y = b x := Subtype.ext (congrArg Units.val (mul_inv_eq_one.mp hy))
      have hη : η y = η x := Units.ext (congrArg ι he)
      change η y ∈ V
      rw [hη]
      exact hx
    · change x*x⁻¹ ∈ χ.ker
      rw [mul_inv_cancel]
      exact χ.ker.one_mem
  · apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,hn,?_⟩
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply,MonoidHom.one_apply]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    change ι (b x)^n = 1
    have hb : b x ^ n = 1 := Subtype.ext (hp x)
    rw [← map_pow,hb,map_one]

theorem hecke_of_open_reciprocity {R F G L : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Group G] [Field L] [CharZero L] (recip : IdeleClassGroup R F →* G) (χ : G →* Lˣ)
    (ho : IsOpen ((χ.comp recip).ker : Set (IdeleClassGroup R F)))
    (C : Set (IdeleClassGroup R F)) (hc : IsCompact C)
    (hrep : ∀ x, ∃ y ∈ C, x*y⁻¹ ∈ (χ.comp recip).ker) :
    ∃ (η : IdeleClassGroup R F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (χ (recip x) : L) ∧ ι a = (η x : ℂ) :=
  finite_complex_character (χ.comp recip) ho
    (finite_values_of_open_kernel _ ho C hc hrep)

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField
noncomputable section
set_option maxHeartbeats 3000000

-- Local compactness is used only on the exceptional unit groups.
theorem compact_unit_exponent {U D : Type*} [Group U] [Group D]
    [TopologicalSpace U] [IsTopologicalGroup U] (ψ : U →* D)
    (hc : IsCompact (Set.univ : Set U)) (ho : IsOpen (ψ.ker : Set U)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ψ x ^ n = 1 := by
  classical
  have hf : (ψ.range : Set D).Finite := finite_values_of_open_kernel ψ ho Set.univ hc
    (fun x => ⟨x,Set.mem_univ x,by rw [mul_inv_cancel]; exact ψ.ker.one_mem⟩)
  letI : Fintype ψ.range := hf.fintype
  refine ⟨Fintype.card ψ.range,Fintype.card_pos,?_⟩
  intro x
  let y : ψ.range := ⟨ψ x,x,rfl⟩
  have h : y ^ Fintype.card ψ.range = 1 := pow_card_eq_one
  exact congrArg (fun z : ψ.range => (z : D)) h

-- A finite class quotient suffices. No finite ray quotient, global open
-- kernel or compact system of global representatives is assumed.
theorem local_to_global_exponent {I V C D : Type*} [Group I] [TopologicalSpace I]
    [IsTopologicalGroup I] [Group C] [Fintype C]
    [CommGroup D] [TopologicalSpace D] [T2Space D] [IsTopologicalGroup D]
    (ψ : I →* D) (hψ : Continuous ψ) (cl : I →* C)
    (U : V → Subgroup I) (S : Finset V)
    (hgen : (cl.ker : Set I) ⊆ closure ((⨆ v, U v : Subgroup I) : Set I))
    (hun : ∀ v ∉ S, U v ≤ ψ.ker)
    (hram : ∀ v ∈ S, IsCompact (Set.univ : Set (U v)) ∧
      IsOpen ((ψ.comp (U v).subtype).ker : Set (U v))) :
    ∃ n : ℕ, 0 < n ∧ ψ ^ n = 1 := by
  classical
  have aux (T : Finset V) (hT : T ⊆ S) :
      ∃ n : ℕ, 0 < n ∧ ∀ v ∈ T, ∀ x ∈ U v, ψ x ^ n = 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,Nat.one_pos,by simp⟩
    | @insert v T _ ih =>
      obtain ⟨n,hn,h⟩ := ih (fun _ hw => hT (Finset.mem_insert_of_mem hw))
      obtain ⟨hc,ho⟩ := hram v (hT (Finset.mem_insert_self v T))
      obtain ⟨m,hm,he⟩ := compact_unit_exponent (ψ.comp (U v).subtype) hc ho
      refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
      intro w hw x hx
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · have hx' : ψ x ^ m = 1 := he ⟨x,hx⟩
        rw [pow_mul,hx',one_pow]
      · rw [Nat.mul_comm,pow_mul,h w hw' x hx,one_pow]
  obtain ⟨n,hn,h⟩ := aux S (Finset.Subset.refl S)
  have hsub : (⨆ v, U v) ≤ (ψ ^ n).ker := by
    apply iSup_le
    intro v x hx
    change (ψ ^ n) x = 1
    rw [MonoidHom.pow_apply]
    by_cases hv : v ∈ S
    · exact h v hv x hx
    · rw [show ψ x = 1 from hun v hv hx,one_pow]
  have hcl : IsClosed ((ψ ^ n).ker : Set I) := by
    have hcont : Continuous (fun x => (ψ ^ n) x) := by
      simp only [MonoidHom.pow_apply]
      exact hψ.pow n
    exact isClosed_eq hcont continuous_const
  refine ⟨Fintype.card C * n,Nat.mul_pos Fintype.card_pos hn,?_⟩
  apply MonoidHom.ext
  intro x
  have hx : x ^ Fintype.card C ∈ cl.ker := by
    change cl (x ^ Fintype.card C) = 1
    rw [map_pow,pow_card_eq_one]
  have he : (ψ ^ n) (x ^ Fintype.card C) = 1 :=
    closure_minimal (show ((⨆ v, U v : Subgroup I) : Set I) ⊆ ((ψ ^ n).ker : Set I)
      from fun _ ha => hsub ha) hcl (hgen hx)
  rw [MonoidHom.pow_apply,map_pow] at he
  rw [MonoidHom.pow_apply,MonoidHom.one_apply,pow_mul]
  exact he

theorem hecke_of_local_units {R F G L V C : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Group G] [Field L] [CharZero L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    [Group C] [Fintype C] (recip : IdeleClassGroup R F →* G) (χ : G →* Lˣ)
    (hχ : Continuous (χ.comp recip)) (cl : IdeleClassGroup R F →* C)
    (U : V → Subgroup (IdeleClassGroup R F)) (S : Finset V)
    (hgen : (cl.ker : Set (IdeleClassGroup R F)) ⊆
      closure ((⨆ v, U v : Subgroup (IdeleClassGroup R F)) : Set (IdeleClassGroup R F)))
    (hun : ∀ v ∉ S, U v ≤ (χ.comp recip).ker)
    (hram : ∀ v ∈ S, IsCompact (Set.univ : Set (U v)) ∧
      IsOpen (((χ.comp recip).comp (U v).subtype).ker : Set (U v))) :
    ∃ (η : IdeleClassGroup R F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (χ (recip x) : L) ∧ ι a = (η x : ℂ) := by
  let ψ := χ.comp recip
  obtain ⟨n,hn,he⟩ := local_to_global_exponent ψ hχ cl U S hgen hun hram
  have hval := TrackDRankOne.bounded_exponent_finite_values ψ n hn he
  have hf : (Set.range ψ).Finite := by
    refine Set.Finite.of_finite_image (f := fun u : Lˣ => (u : L)) ?_ (fun _ _ _ _ h => Units.ext h)
    apply hval.subset
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  have ho : IsOpen (ψ.ker : Set (IdeleClassGroup R F)) := by
    have heq : (ψ.ker : Set (IdeleClassGroup R F)) = ψ ⁻¹' (Set.range ψ \ {1})ᶜ := by
      ext x
      change ψ x = 1 ↔ ¬ (ψ x ∈ Set.range ψ ∧ ψ x ≠ 1)
      simp [Set.mem_range_self]
    rw [heq]
    have hf' : (Set.range ψ \ {1}).Finite := hf.subset Set.sdiff_subset
    exact hf'.isClosed.isOpen_compl.preimage hχ
  exact finite_complex_character ψ ho hf

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open IsLocalRing
set_option maxHeartbeats 3000000

-- At real places a continuous character into a totally disconnected
-- group kills the positive half-line. Thus only the sign can remain.
theorem real_place_square {D : Type*} [Group D] [TopologicalSpace D]
    [TotallyDisconnectedSpace D] (ψ : ℝˣ →* D) (hψ : Continuous ψ) (x : ℝˣ) :
    ψ x ^ 2 = 1 := by
  let e (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'
  have he : Continuous e := by
    apply Units.continuous_iff.mpr
    exact ⟨Real.continuous_exp,Real.continuous_exp.inv₀ (fun t => (Real.exp_pos t).ne')⟩
  have h : e (Real.log ((x : ℝ)^2)) = x ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact Real.exp_log (sq_pos_of_ne_zero x.ne_zero)
  have h₀ : e 0 = 1 := Units.ext Real.exp_zero
  have hs := (isPreconnected_range (hψ.comp he)).subsingleton
  have hh : ψ (e (Real.log ((x : ℝ)^2))) = ψ (e 0) :=
    hs ⟨Real.log ((x : ℝ)^2),rfl⟩ ⟨0,rfl⟩
  rw [h,h₀,map_pow,map_one] at hh
  exact hh

-- The algebraic formula need hold only on a small open subgroup.
theorem open_kernel_of_local_formula {I U L : Type*} [Fintype I]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Field L]
    (χ : U →* Lˣ) (H : Subgroup U) (ho : IsOpen (H : Set U))
    (τ : I → H → Lˣ) (w : I → ℤ)
    (loc : ∀ u : H, χ u = ∏ i, τ i u ^ (- w i)) (hw : ∀ i, w i = 0) :
    IsOpen (χ.ker : Set U) := by
  have h := Compatible24.zero_weights_on_units (χ.comp H.subtype) τ w loc hw
  refine Subgroup.isOpen_mono ?_ ho
  intro x hx
  have he := DFunLike.congr_fun h (⟨x,hx⟩ : H)
  exact he

theorem open_kernel_away {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [TopologicalSpace R] [IsTopologicalRing R]
    (χ : Rˣ →* Sˣ) (p : ℕ) (hp : (p : ResidueField R) = 0)
    (hp' : (p : ResidueField S) ≠ 0)
    (sep : ∀ z : S, (∀ n : ℕ, z ∈ maximalIdeal S ^ n) → z = 0)
    (hop : ∀ m : ℕ, IsOpen ((maximalIdeal R ^ m : Ideal R) : Set R))
    (cont : ∀ n : ℕ, ∃ m : ℕ, ∀ u : Rˣ, (u:R)-1 ∈ maximalIdeal R ^ m →
      (χ u:S)-1 ∈ maximalIdeal S ^ n) :
    IsOpen (χ.ker : Set Rˣ) := by
  obtain ⟨m,hm⟩ := away_principal_kernel χ p hp hp' sep cont
  have ho : IsOpen {u : Rˣ | (u:R)-1 ∈ maximalIdeal R ^ m} :=
    (hop m).preimage (Units.continuous_val.sub continuous_const)
  have h1 : (1 : Rˣ) ∈ {u : Rˣ | (u:R)-1 ∈ maximalIdeal R ^ m} := by simp
  apply χ.ker.isOpen_of_mem_nhds (g := 1)
  exact Filter.mem_of_superset (ho.mem_nhds h1) (fun u hu => hm u hu)

end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {F : Type*} [Field F] [NumberField F]

-- Descend an idelic divisor homomorphism through principal ideles.
-- In particular the target already has the number field class number.
theorem class_map_of_divisor
    (d : IdeleGroup (𝓞 F) F →* (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hd : ∀ u : Fˣ, d (IdeleGroup.unitEmbedding (𝓞 F) F u) =
      toPrincipalIdeal (𝓞 F) F u) :
    ∃ cl : IdeleClassGroup (𝓞 F) F →* ClassGroup (𝓞 F),
      ∀ x, cl x = 1 ↔ ∃ y : IdeleGroup (𝓞 F) F, d y = 1 ∧
        QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) y = x := by
  let P := (toPrincipalIdeal (𝓞 F) F).range
  let H := IdeleGroup.principalSubgroup (𝓞 F) F
  let q := QuotientGroup.mk' H
  let e : ClassGroup (𝓞 F) ≃* (FractionalIdeal (𝓞 F)⁰ F)ˣ ⧸ P := ClassGroup.equiv F
  let φ := (QuotientGroup.mk' P).comp d
  have hp : H ≤ φ.ker := by
    rintro _ ⟨u,rfl⟩
    change (QuotientGroup.mk' P) (d (IdeleGroup.unitEmbedding (𝓞 F) F u)) = 1
    rw [hd]
    exact (QuotientGroup.eq_one_iff (N := P) _).mpr ⟨u,rfl⟩
  let f := QuotientGroup.lift H φ hp
  let cl := e.symm.toMonoidHom.comp f
  have hcl (y : IdeleGroup (𝓞 F) F) : cl (q y) = 1 ↔ d y ∈ P := by
    change e.symm (QuotientGroup.mk' P (d y)) = 1 ↔ _
    rw [← map_one e.symm,e.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff (N := P) (d y)
  refine ⟨cl,?_⟩
  intro x
  constructor
  · obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
    intro h
    obtain ⟨u,hu⟩ := (hcl y).mp h
    let a := IdeleGroup.unitEmbedding (𝓞 F) F u
    have ha : q a = 1 := (QuotientGroup.eq_one_iff (N := H) a).mpr ⟨u,rfl⟩
    have he : d a = d y := (hd u).trans hu
    refine ⟨y*a⁻¹,by rw [map_mul,map_inv,he,mul_inv_cancel],?_⟩
    change q (y*a⁻¹) = q y
    rw [map_mul,map_inv,ha,inv_one]
    exact mul_one (q y)
  · rintro ⟨y,hy,rfl⟩
    apply (hcl y).mpr
    rw [hy]
    exact P.one_mem

-- Only ideles of divisor one need local approximation. No assumption
-- about the generation of a class group kernel is needed here.
theorem hecke_of_idelic_divisor {G L V : Type*}
    [Group G] [Field L] [CharZero L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    (recip : IdeleClassGroup (𝓞 F) F →* G) (χ : G →* Lˣ)
    (hχ : Continuous (χ.comp recip))
    (d : IdeleGroup (𝓞 F) F →* (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hd : ∀ u : Fˣ, d (IdeleGroup.unitEmbedding (𝓞 F) F u) =
      toPrincipalIdeal (𝓞 F) F u)
    (U : V → Subgroup (IdeleClassGroup (𝓞 F) F)) (S : Finset V)
    (hu : ∀ y, d y = 1 → QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) y ∈
      closure ((⨆ v, U v : Subgroup (IdeleClassGroup (𝓞 F) F)) : Set (IdeleClassGroup (𝓞 F) F)))
    (hun : ∀ v ∉ S, U v ≤ (χ.comp recip).ker)
    (hram : ∀ v ∈ S, IsCompact (Set.univ : Set (U v)) ∧
      IsOpen (((χ.comp recip).comp (U v).subtype).ker : Set (U v))) :
    ∃ (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (χ (recip x) : L) ∧ ι a = (η x : ℂ) := by
  obtain ⟨cl,hcl⟩ := class_map_of_divisor d hd
  refine hecke_of_local_units recip χ hχ cl U S ?_ hun hram
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (hcl x).mp hx
  exact hu y hy

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type*} [Field F] [NumberField F]

-- The multiplicative valuation of a uniformizer is exp (-1).
def idele_order (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) : ℤ :=
  -WithZero.log (Valued.v (x.val.2 v))

theorem idele_order_cofinite (x : IdeleGroup (𝓞 F) F) :
    ∀ᶠ v in Filter.cofinite, idele_order x v = 0 := by
  filter_upwards [(AdeleRing.isUnit_iff.mp x.isUnit).2.2] with v hv
  rw [idele_order,hv,WithZero.log_one,neg_zero]

theorem idele_order_mul (x y : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    idele_order (x*y) v = idele_order x v + idele_order y v := by
  have hn (z : IdeleGroup (𝓞 F) F) : Valued.v (z.val.2 v) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp z.isUnit).2.1 v)
  change -WithZero.log (Valued.v (x.val.2 v * y.val.2 v)) = _
  rw [map_mul,WithZero.log_mul (hn x) (hn y)]
  unfold idele_order
  abel

def idele_factor (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal (𝓞 F)⁰ F :=
  (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ idele_order x v

theorem idele_factor_finite (x : IdeleGroup (𝓞 F) F) :
    Function.HasFiniteMulSupport (idele_factor x) := by
  have h : ∀ᶠ v in Filter.cofinite, idele_factor x v = 1 := by
    filter_upwards [idele_order_cofinite x] with v hv
    rw [idele_factor,hv,zpow_zero]
  exact h

def idele_divisor (F : Type*) [Field F] [NumberField F] :
    IdeleGroup (𝓞 F) F →* (FractionalIdeal (𝓞 F)⁰ F)ˣ where
  toFun x := Units.mk0 (∏ᶠ v, idele_factor x v)
    (finprod_ne_zero (fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)))
  map_one' := by
    apply Units.ext
    change (∏ᶠ v, idele_factor (1 : IdeleGroup (𝓞 F) F) v) = 1
    have he (v : HeightOneSpectrum (𝓞 F)) :
        idele_order (1 : IdeleGroup (𝓞 F) F) v = 0 := by
      change -WithZero.log (Valued.v (1 : v.adicCompletion F)) = 0
      rw [map_one,WithZero.log_one,neg_zero]
    simp [idele_factor,he]
  map_mul' x y := by
    apply Units.ext
    change (∏ᶠ v, idele_factor (x*y) v) = (∏ᶠ v, idele_factor x v) * (∏ᶠ v, idele_factor y v)
    rw [← finprod_mul_distrib (idele_factor_finite x) (idele_factor_finite y)]
    apply finprod_congr
    intro v
    have hv : (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
    simp only [idele_factor,idele_order_mul,zpow_add₀ hv]

theorem idele_divisor_principal (u : Fˣ) :
    idele_divisor F (IdeleGroup.unitEmbedding (𝓞 F) F u) = toPrincipalIdeal (𝓞 F) F u := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  obtain ⟨n,d,hnd⟩ := IsLocalization.exists_mk'_eq (𝓞 F)⁰ (u : F)
  have hn : n ≠ 0 := by
    intro he
    apply u.ne_zero
    rw [← hnd,he,IsFractionRing.mk'_eq_div,map_zero,zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.property
  change (∏ᶠ v, idele_factor (IdeleGroup.unitEmbedding (𝓞 F) F u) v) =
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)
  refine Eq.trans ?_ ((FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction
    (K := F) hn d).trans (congrArg (FractionalIdeal.spanSingleton (𝓞 F)⁰) hnd))
  apply finprod_congr
  intro v
  unfold idele_factor
  apply congrArg (fun n : ℤ => (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)^n)
  have hv : idele_order (IdeleGroup.unitEmbedding (𝓞 F) F u) v =
      -WithZero.log (v.valuation F (u : F)) := by
    change -WithZero.log (Valued.v ((u : F) : v.adicCompletion F)) = _
    rw [valuedAdicCompletion_eq_valuation']
  rw [hv,← hnd,valuation_of_mk',intValuation_if_neg _ hn,intValuation_if_neg _ hd,
    ← WithZero.exp_sub,WithZero.log_exp]
  abel

theorem idele_divisor_kernel (x : IdeleGroup (𝓞 F) F) :
    idele_divisor F x = 1 ↔ ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (x.val.2 v) = 1 := by
  constructor
  · intro hx v
    have he : (∏ᶠ w, idele_factor x w) = 1 :=
      congrArg (fun z : (FractionalIdeal (𝓞 F)⁰ F)ˣ => z.val) hx
    have hc : FractionalIdeal.count F v (∏ᶠ w, idele_factor x w) = idele_order x v :=
      FractionalIdeal.count_finprod F v (idele_order x) (idele_order_cofinite x)
    rw [he,FractionalIdeal.count_one] at hc
    have hz : WithZero.log (Valued.v (x.val.2 v)) = 0 := neg_eq_zero.mp hc.symm
    have hn : Valued.v (x.val.2 v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp x.isUnit).2.1 v)
    rw [← WithZero.exp_log hn,hz,WithZero.exp_zero]
  · intro hx
    apply Units.ext
    change (∏ᶠ w, idele_factor x w) = 1
    simp [idele_factor,idele_order,hx]

theorem hecke_of_local_approximation {G L V : Type*}
    [Group G] [Field L] [CharZero L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    (recip : IdeleClassGroup (𝓞 F) F →* G) (χ : G →* Lˣ)
    (hχ : Continuous (χ.comp recip))
    (U : V → Subgroup (IdeleClassGroup (𝓞 F) F)) (S : Finset V)
    (hu : ∀ y : IdeleGroup (𝓞 F) F, (∀ v : HeightOneSpectrum (𝓞 F), Valued.v (y.val.2 v) = 1) → QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) y ∈
      closure ((⨆ v, U v : Subgroup (IdeleClassGroup (𝓞 F) F)) : Set (IdeleClassGroup (𝓞 F) F)))
    (hun : ∀ v ∉ S, U v ≤ (χ.comp recip).ker)
    (hram : ∀ v ∈ S, IsCompact (Set.univ : Set (U v)) ∧
      IsOpen (((χ.comp recip).comp (U v).subtype).ker : Set (U v))) :
    ∃ (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (χ (recip x) : L) ∧ ι a = (η x : ℂ) := by
  exact hecke_of_idelic_divisor recip χ hχ (idele_divisor F) idele_divisor_principal U S
    (fun y hy => hu y ((idele_divisor_kernel y).mp hy)) hun hram

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The closed kernel contains the whole product as soon as it
contains each individual coordinate. -/
theorem product_kernel {ι : Type*} {U : ι → Type*} [∀ i, Group (U i)]
    [∀ i, TopologicalSpace (U i)] {D : Type*} [Group D] [TopologicalSpace D] [T2Space D]
    (ψ : (∀ i, U i) →* D) (hc : Continuous ψ)
    (hl : ∀ i (x : ∀ j, U j), (∀ j, j ≠ i → x j = 1) → ψ x = 1) :
    ∀ x, ψ x = 1 := by
  intro x
  let t (s : Finset ι) : ∀ i, U i := fun i => if i ∈ s then x i else 1
  have he (s : Finset ι) : ψ (t s) = 1 := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : t ∅ = 1 := by funext i; simp [t]
      rw [ht,map_one]
    | @insert i s _ ih =>
      have h := hl i (t (insert i s) * (t s)⁻¹) (by
        intro j hj
        simp only [Pi.mul_apply,Pi.inv_apply,t,Finset.mem_insert,hj,false_or,mul_inv_cancel])
      rw [map_mul,map_inv,ih,inv_one,mul_one] at h
      exact h
  have ht : Tendsto t atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact (if_pos (show i ∈ s from hs (Finset.mem_singleton_self i))).symm
  exact tendsto_nhds_unique ((hc.tendsto x).comp ht)
    (show Tendsto (ψ ∘ t) atTop (𝓝 (1 : D)) from
      tendsto_const_nhds.congr' (Eventually.of_forall fun s => (he s).symm))

variable (F : Type*) [Field F] [NumberField F]

abbrev localIntegralProduct := ∀ v : HeightOneSpectrum (𝓞 F), ↥(v.adicCompletionIntegers F)

def finite_integral_map : localIntegralProduct F →* AdeleRing (𝓞 F) F where
  toFun x := (1, RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite x)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply FiniteAdeleRing.ext
      intro v
      rfl
  map_mul' x y := by
    apply Prod.ext
    · exact (one_mul _).symm
    · apply FiniteAdeleRing.ext
      intro v
      rfl

theorem finite_integral_continuous : Continuous (finite_integral_map F) := by
  have h : Continuous (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite) :=
    RestrictedProduct.isEmbedding_structureMap.continuous
  exact (continuous_const (y := (1 : InfiniteAdeleRing F))).prodMk h

abbrev localUnitProduct := ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletionIntegers F)ˣ

def finite_unit_map : localUnitProduct F →* IdeleGroup (𝓞 F) F :=
  (Units.map (finite_integral_map F)).comp
    (MulEquiv.piUnits.symm.toMonoidHom)

theorem finite_unit_continuous : Continuous (finite_unit_map F) := by
  have h : Continuous (Units.map (finite_integral_map F)) :=
    (finite_integral_continuous F).units_map _
  exact h.comp (ContinuousMulEquiv.piUnits (M := fun v : HeightOneSpectrum (𝓞 F) =>
    ↥(v.adicCompletionIntegers F))).symm.continuous

variable {F}

/-- Split a divisor-zero idele into actual integral local units and
an idele which has only an archimedean component. -/
theorem unit_part (y : IdeleGroup (𝓞 F) F) (hy : idele_divisor F y = 1) :
    ∃ x : localUnitProduct F, (y * (finite_unit_map F x)⁻¹).val.2 = 1 := by
  have h := (idele_divisor_kernel y).mp hy
  let z (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletionIntegers F :=
    ⟨y.val.2 v,(h v).le⟩
  have hz (v) : IsUnit (z v) := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr (h v)
  let x : localUnitProduct F := fun v => (hz v).unit
  have eq : y.val.2 = (finite_unit_map F x).val.2 := by
    apply FiniteAdeleRing.ext
    intro v
    rfl
  refine ⟨x,?_⟩
  let a := finite_unit_map F x
  change y.val.2 * (a⁻¹).val.2 = 1
  rw [eq]
  exact congrArg (fun b : AdeleRing (𝓞 F) F => b.2) a.val_inv

/-- A finite exceptional set of local exponents gives one exponent for
the full finite integral idele product, without a density hypothesis. -/
theorem finite_unit_exponent {D : Type*} [CommGroup D] [TopologicalSpace D]
    [IsTopologicalGroup D] [T2Space D] (ψ : localUnitProduct F →* D)
    (hc : Continuous ψ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hun : ∀ v ∉ S, ∀ x : localUnitProduct F, (∀ w, w ≠ v → x w = 1) → ψ x = 1)
    (hr : ∀ v ∈ S, ∃ m : ℕ, 0 < m ∧
      ∀ x : localUnitProduct F, (∀ w, w ≠ v → x w = 1) → ψ x ^ m = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ψ x ^ n = 1 := by
  have aux (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : T ⊆ S) :
      ∃ n : ℕ, 0 < n ∧ ∀ v ∈ T, ∀ x : localUnitProduct F,
        (∀ w, w ≠ v → x w = 1) → ψ x ^ n = 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,Nat.one_pos,by simp⟩
    | @insert v T _ ih =>
      obtain ⟨n,hn,h⟩ := ih (fun _ hw => hT (Finset.mem_insert_of_mem hw))
      obtain ⟨m,hm,he⟩ := hr v (hT (Finset.mem_insert_self v T))
      refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
      intro w hw x hx
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [pow_mul,he x hx,one_pow]
      · rw [Nat.mul_comm,pow_mul,h w hw' x hx,one_pow]
  obtain ⟨n,hn,h⟩ := aux S (Finset.Subset.refl S)
  have hcont : Continuous (ψ ^ n) := by
    change Continuous (fun x => (ψ ^ n) x)
    simp only [MonoidHom.pow_apply]
    exact hc.pow n
  have he : ∀ x, (ψ ^ n) x = 1 := by
    apply product_kernel (U := fun v : HeightOneSpectrum (𝓞 F) =>
      (v.adicCompletionIntegers F)ˣ) _ hcont
    intro v x hx
    rw [MonoidHom.pow_apply]
    by_cases hv : v ∈ S
    · exact h v hv x hx
    · rw [hun v hv x hx,one_pow]
  exact ⟨n,hn,fun x => by rw [← MonoidHom.pow_apply]; exact he x⟩

/-- A continuous reciprocity pullback with the local sign and unit
bounds gives a finite complex Hecke character. No approximation or
global open-kernel hypothesis is supplied. -/
theorem hecke_of_local_exponents {L : Type*} [Field L] [CharZero L]
    [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    (ψ : IdeleClassGroup (𝓞 F) F →* Lˣ) (hχ : Continuous ψ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hinf : ∀ y : IdeleGroup (𝓞 F) F, y.val.2 = 1 →
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) y) ^ 2 = 1)
    (hun : ∀ v ∉ S, ∀ x : localUnitProduct F, (∀ w, w ≠ v → x w = 1) →
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) (finite_unit_map F x)) = 1)
    (hr : ∀ v ∈ S, ∃ m : ℕ, 0 < m ∧ ∀ x : localUnitProduct F,
      (∀ w, w ≠ v → x w = 1) →
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F) (finite_unit_map F x)) ^ m = 1) :
    ∃ (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (ψ x : L) ∧ ι a = (η x : ℂ) := by
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  let φ := ψ.comp q
  have cq : Continuous q := QuotientGroup.continuous_mk
  have cont : Continuous (φ.comp (finite_unit_map F)) :=
    (hχ.comp cq).comp (finite_unit_continuous F)
  obtain ⟨m,hm,hu⟩ := finite_unit_exponent (F := F) _ cont S hun hr
  obtain ⟨cl,hcl⟩ := class_map_of_divisor (idele_divisor F) idele_divisor_principal
  let d := Fintype.card (ClassGroup (𝓞 F))
  let n := d * (2*m)
  have hn : 0 < n := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (by decide) hm)
  have he : ψ ^ n = 1 := by
    apply MonoidHom.ext
    intro z
    have hclz : cl (z ^ d) = 1 := by rw [map_pow]; exact pow_card_eq_one
    obtain ⟨y,hy,ey⟩ := (hcl (z ^ d)).mp hclz
    obtain ⟨x,hx⟩ := unit_part y hy
    let a := finite_unit_map F x
    have ha : φ a ^ m = 1 := hu x
    have hb : φ (y * a⁻¹) ^ 2 = 1 := hinf _ hx
    have hfac : φ y = φ (y * a⁻¹) * φ a := by rw [← map_mul,mul_assoc,inv_mul_cancel,mul_one]
    rw [MonoidHom.pow_apply,MonoidHom.one_apply,show n = d*(2*m) from rfl,pow_mul,
        ← map_pow,← ey]
    change φ y ^ (2*m) = 1
    rw [hfac,mul_pow,pow_mul,hb,one_pow,one_mul,Nat.mul_comm 2 m,pow_mul,ha,one_pow]
  have hval := TrackDRankOne.bounded_exponent_finite_values ψ n hn he
  have hf : (Set.range ψ).Finite := by
    refine Set.Finite.of_finite_image (f := fun u : Lˣ => (u : L)) ?_ (fun _ _ _ _ h => Units.ext h)
    apply hval.subset
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  have ho : IsOpen (ψ.ker : Set (IdeleClassGroup (𝓞 F) F)) := by
    have heq : (ψ.ker : Set (IdeleClassGroup (𝓞 F) F)) = ψ ⁻¹' (Set.range ψ \ {1})ᶜ := by
      ext x
      change ψ x = 1 ↔ ¬ (ψ x ∈ Set.range ψ ∧ ψ x ≠ 1)
      simp [Set.mem_range_self]
    rw [heq]
    have hf' : (Set.range ψ \ {1}).Finite := hf.subset Set.sdiff_subset
    exact hf'.isClosed.isOpen_compl.preimage hχ
  exact finite_complex_character ψ ho hf

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type*} [Field F] [NumberField F]

/-- Join the square of a purely infinite idele to 1 inside the actual
idele group of a totally real number field. -/
theorem infinite_idele_square [IsTotallyReal F] {D : Type*} [Group D]
    [TopologicalSpace D] [TotallyDisconnectedSpace D]
    (ψ : IdeleGroup (𝓞 F) F →* D) (hc : Continuous ψ)
    (y : IdeleGroup (𝓞 F) F) (hy : y.val.2 = 1) : ψ y ^ 2 = 1 := by
  let e (v : InfinitePlace F) : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  let l (v : InfinitePlace F) := Real.log ((e v (y.val.1 v))^2)
  let a (t : ℝ) : InfiniteAdeleRing F := fun v => (e v).symm (Real.exp (t * l v))
  have ca : Continuous a := by
    apply continuous_pi
    intro v
    have h : Continuous (e v).symm :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal
        (IsTotallyReal.isReal v)).symm.continuous
    exact h.comp (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hm (t : ℝ) : a t * a (-t) = 1 := by
    funext v
    change (e v).symm (Real.exp (t * l v)) * (e v).symm (Real.exp (-t * l v)) = 1
    rw [← map_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,map_one]
  let z (t : ℝ) : IdeleGroup (𝓞 F) F :=
    ⟨(a t,1),(a (-t),1),Prod.ext (hm t) (one_mul _),
      Prod.ext ((mul_comm _ _).trans (hm t)) (one_mul _)⟩
  have cz : Continuous z := by
    apply Units.continuous_iff.mpr
    exact ⟨ca.prodMk continuous_const,(ca.comp continuous_neg).prodMk continuous_const⟩
  have hz : z 0 = 1 := by
    apply Units.ext
    apply Prod.ext
    · funext v
      change (e v).symm (Real.exp (0 * l v)) = 1
      rw [zero_mul,Real.exp_zero,map_one]
    · rfl
  have h1 : z 1 = y ^ 2 := by
    apply Units.ext
    rw [pow_two,Units.val_mul]
    apply Prod.ext
    · funext v
      have hn := (AdeleRing.isUnit_iff.mp y.isUnit).1 v
      change (e v).symm (Real.exp (1 * l v)) = y.val.1 v * y.val.1 v
      have hn' : e v (y.val.1 v) ≠ 0 := by
        intro h
        exact hn ((e v).injective (h.trans (map_zero (e v)).symm))
      rw [one_mul,show l v = Real.log ((e v (y.val.1 v))^2) from rfl,
        Real.exp_log (sq_pos_of_ne_zero hn'),
        pow_two,map_mul,RingEquiv.symm_apply_apply]
    · change (1 : FiniteAdeleRing (𝓞 F) F) = y.val.2 * y.val.2
      rw [hy,one_mul]
  have h : ψ (z 1) = ψ (z 0) :=
    (isPreconnected_range (hc.comp cz)).subsingleton ⟨1,rfl⟩ ⟨0,rfl⟩
  rw [h1,hz,map_pow,map_one] at h
  exact h

def one_place_units (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletionIntegers F)ˣ →* localUnitProduct F :=
  MonoidHom.mulSingle (fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F)ˣ) v

theorem one_place_recover (v : HeightOneSpectrum (𝓞 F)) (x : localUnitProduct F)
    (h : ∀ w, w ≠ v → x w = 1) : one_place_units v (x v) = x := by
  funext w
  change Pi.mulSingle (M := fun u : HeightOneSpectrum (𝓞 F) =>
    (u.adicCompletionIntegers F)ˣ) v (x v) w = x w
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hw,h w hw]

/-- Only open kernels at exceptional finite places are inputs to the
finite-image step. Real signs and finite-unit approximation are proved above. -/
theorem hecke_of_exceptional_kernels [IsTotallyReal F]
    {L : Type*} [Field L] [CharZero L] [TopologicalSpace L] [T2Space L]
    [IsTopologicalRing L] [TotallyDisconnectedSpace Lˣ]
    (ψ : IdeleClassGroup (𝓞 F) F →* Lˣ) (hχ : Continuous ψ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      let φ := (ψ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F))).comp
        ((finite_unit_map F).comp (one_place_units v))
      (v ∉ S → φ = 1) ∧
      (v ∈ S → IsCompact (Set.univ : Set (v.adicCompletionIntegers F)ˣ) ∧
        IsOpen (φ.ker : Set (v.adicCompletionIntegers F)ˣ))) :
    ∃ (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L, (a : L) = (ψ x : L) ∧ ι a = (η x : ℂ) := by
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  have cq : Continuous q := QuotientGroup.continuous_mk
  refine hecke_of_local_exponents ψ hχ S (infinite_idele_square (ψ.comp q) (hχ.comp cq)) ?_ ?_
  · intro v hv x hx
    have h := DFunLike.congr_fun ((hlocal v).1 hv) (x v)
    rw [← one_place_recover v x hx]
    exact h
  · intro v hv
    obtain ⟨hc,ho⟩ := (hlocal v).2 hv
    obtain ⟨m,hm,h⟩ := compact_unit_exponent
      ((ψ.comp q).comp ((finite_unit_map F).comp (one_place_units v))) hc ho
    refine ⟨m,hm,?_⟩
    intro x hx
    rw [← one_place_recover v x hx]
    exact h (x v)

end
end PaperIII.RankOne23

namespace PaperIII.RankOne23
open IsLocalRing Topology

/-- Continuity on the units of an adic local ring gives uniform
congruence control at one. In particular no congruence modulus has to
be provided as part of a local reciprocity input. -/
theorem adic_unit_control {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace S] [IsTopologicalRing S]
    (hR : IsAdic (maximalIdeal R)) (hS : IsAdic (maximalIdeal S))
    (χ : Rˣ →* Sˣ) (hc : Continuous χ) (n : ℕ) :
    ∃ m : ℕ, ∀ u : Rˣ, (u:R)-1 ∈ maximalIdeal R ^ m →
      (χ u:S)-1 ∈ maximalIdeal S ^ n := by
  letI : IsOpenUnits R := IsOpenUnits.of_isAdic hR (by
    exact le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm)
  let U := {u : Rˣ | (χ u:S)-1 ∈ maximalIdeal S ^ n}
  have ho : IsOpen U := ((isAdic_iff.mp hS).1 n).preimage
    ((Units.continuous_val.comp hc).sub continuous_const)
  have he : IsOpen ((Units.val : Rˣ → R) '' U) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap U ho
  have h1 : (1 : R) ∈ Units.val '' U := ⟨1,by simp [U],rfl⟩
  obtain ⟨m,hm⟩ := (isAdic_iff.mp hR).2 _
    ((he.preimage (continuous_const.add continuous_id : Continuous (fun x : R => 1+x))).mem_nhds
      (show (1:R)+0 ∈ Units.val '' U by simpa using h1))
  refine ⟨m,fun u hu => ?_⟩
  have hx : (1:R) + ((u:R)-1) ∈ Units.val '' U := hm hu
  rw [add_comm,sub_add_cancel] at hx
  obtain ⟨v,hv,e⟩ := hx
  have ev : v = u := Units.val_injective e
  subst v
  exact hv

/-- A continuous unit character at a place of different residue
characteristic has open kernel. Hausdorffness separates the target,
and both congruence filtrations are derived from the adic topologies. -/
theorem open_kernel_away_adic {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    (hR : IsAdic (maximalIdeal R)) (hS : IsAdic (maximalIdeal S))
    (χ : Rˣ →* Sˣ) (hc : Continuous χ)
    (p : ℕ) (hp : (p : ResidueField R) = 0) (hp' : (p : ResidueField S) ≠ 0) :
    IsOpen (χ.ker : Set Rˣ) := by
  refine open_kernel_away χ p hp hp' ?_ (isAdic_iff.mp hR).1 (adic_unit_control hR hS χ hc)
  intro z hz
  by_contra hn
  obtain ⟨n,hn'⟩ := (isAdic_iff.mp hS).2 _ (isClosed_singleton.isOpen_compl.mem_nhds
    (show (0:S) ∈ ({z} : Set S)ᶜ from Ne.symm hn))
  exact hn' (hz n) rfl

end PaperIII.RankOne23

namespace PaperIII.RankOne23
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {F : Type*} [Field F] [NumberField F]
variable {L : Type*} [Field L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

/-- Descend an actual continuous Galois character through the closure
of the commutator, before introducing any reciprocity map. -/
def galois_descent (χ : Field.absoluteGaloisGroup F →* Lˣ) (hc : Continuous χ) :
    Field.absoluteGaloisGroupAbelianization F →* Lˣ :=
  QuotientGroup.lift _ χ ((commutator _).topologicalClosure_minimal
    (Group.Abelianization.commutator_le_ker χ)
    (show IsClosed (χ.ker : Set (Field.absoluteGaloisGroup F)) from
      isClosed_singleton.preimage hc))

theorem galois_descent_continuous (χ : Field.absoluteGaloisGroup F →* Lˣ)
    (hc : Continuous χ) : Continuous (galois_descent χ hc) := by
  apply (QuotientGroup.isQuotientMap_mk
    (commutator (Field.absoluteGaloisGroup F)).topologicalClosure).continuous_iff.mpr
  exact hc

/-- A finite complex character on the idèle classes bounding the
pullback also bounds the order of the original Galois character. -/
theorem galois_exponent_of_comparison [CharZero L]
    (χ : Field.absoluteGaloisGroup F →* Lˣ) (hc : Continuous χ)
    (recip : IdeleClassGroup (𝓞 F) F →* Field.absoluteGaloisGroupAbelianization F)
    (hd : DenseRange recip)
    (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ)
    (he : ∀ x, ∃ a : algebraicClosure ℚ L,
      (a : L) = (galois_descent χ hc (recip x) : L) ∧ ι a = (η x : ℂ))
    (n : ℕ) (hn : η ^ n = 1) : χ ^ n = 1 := by
  let φ := galois_descent χ hc
  have hp : (fun y => φ y ^ n) = (fun _ => (1 : Lˣ)) := by
    refine hd.equalizer ((galois_descent_continuous χ hc).pow n) continuous_const ?_
    funext x
    obtain ⟨a,ha,hi⟩ := he x
    have hx : η x ^ n = 1 := by rw [← MonoidHom.pow_apply,hn,MonoidHom.one_apply]
    have h : a ^ n = 1 := by
      apply ι.injective
      change ι (a ^ n) = ι 1
      rw [map_pow,hi,← Units.val_pow_eq_pow_val,hx,Units.val_one,map_one]
    change φ (recip x) ^ n = 1
    apply Units.ext
    change ((galois_descent χ hc (recip x) ^ n : Lˣ) : L) = 1
    rw [Units.val_pow_eq_pow_val,← ha]
    exact congrArg (fun b : algebraicClosure ℚ L => (b : L)) h
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.pow_apply,MonoidHom.one_apply]
  exact congrFun hp (QuotientGroup.mk g : Field.absoluteGaloisGroupAbelianization F)

/-- The remaining reciprocity input is independent of the character.
Only its restrictions to the local units enter the kernel hypotheses. -/
theorem hecke_from_galois [IsTotallyReal F] [CharZero L] [TotallyDisconnectedSpace Lˣ]
    (χ : Field.absoluteGaloisGroup F →* Lˣ) (hc : Continuous χ)
    (recip : IdeleClassGroup (𝓞 F) F →* Field.absoluteGaloisGroupAbelianization F)
    (hr : Continuous recip) (hd : DenseRange recip)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
      let ψ := (galois_descent χ hc).comp recip
      let φ := (ψ.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F))).comp
        ((finite_unit_map F).comp (one_place_units v))
      (v ∉ S → φ = 1) ∧
      (v ∈ S → IsCompact (Set.univ : Set (v.adicCompletionIntegers F)ˣ) ∧
        IsOpen (φ.ker : Set (v.adicCompletionIntegers F)ˣ))) :
    IsOfFinOrder χ ∧
    ∃ (η : IdeleClassGroup (𝓞 F) F →* ℂˣ) (ι : algebraicClosure ℚ L →ₐ[ℚ] ℂ),
      Continuous η ∧ IsOfFinOrder η ∧
      ∀ x, ∃ a : algebraicClosure ℚ L,
        (a : L) = (galois_descent χ hc (recip x) : L) ∧ ι a = (η x : ℂ) := by
  obtain ⟨η,ι,hη,hf,he⟩ := hecke_of_exceptional_kernels ((galois_descent χ hc).comp recip)
    ((galois_descent_continuous χ hc).comp hr) S hlocal
  refine ⟨?_,η,ι,hη,hf,he⟩
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,galois_exponent_of_comparison χ hc recip hd η ι he n h⟩

end
end PaperIII.RankOne23
