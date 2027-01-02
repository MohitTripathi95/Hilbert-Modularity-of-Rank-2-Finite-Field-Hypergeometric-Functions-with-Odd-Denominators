import PaperIII.TrackFFiniteCover
import PaperIII.IndexFiveTorsion
import PaperIII.IndexFiveCentralizer
import PaperIII.RevisedProof83
import PaperIII.RevisedTwistContinuity
import PaperIII.RevisedSemisimpleRestriction
import Mathlib

-- Descent and finite groups | 2.10, 6.6, 6.11, 7.9, 8.3
-- Remaining manuscript obligations are listed in docs/ten-tracks.json.

-- Lemma 6.11: recover both diagonal entries over the trace subfield.
theorem PaperIII.TenTracks.trace_pair_mem {K : Type*} [Field K] (k : Subfield K)
    {a b x y : K} (ha : a ∈ k) (hb : b ∈ k) (hne : a ≠ b)
    (h : x + y ∈ k) (ht : a*x + b*y ∈ k) : x ∈ k ∧ y ∈ k := by
  have hx : x = ((a*x + b*y) - b*(x+y)) / (a-b) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    ring
  have hmem : x ∈ k := by
    rw [hx]
    exact (show ((a*x + b*y) - b*(x+y)) / (a-b) ∈ k from
      k.div_mem (k.sub_mem ht (k.mul_mem hb h)) (k.sub_mem ha hb))
  exact ⟨hmem, by simpa using k.sub_mem h hmem⟩

-- Replay the twist-continuity dependency after the matrix-associativity repair.

-- Replay scalar-extension descent of the eigenpair normalizer bound.

-- Replay scalar-extension transport with explicit beta-reduced matrix-map goals.


namespace PaperIII.Revised83
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- In a group of order 96, two elements sharing an eigenvector over an
-- extension field commute: their commutator fixes that vector and has
-- determinant one, so the characteristic-five torsion argument applies.
theorem commute_of_common_eigenvector {H K : Type*} [Group H] [Fintype H]
    [Field K] (f : ZMod 5 →+* K) (r : H →* Mat)
    (hcard : Fintype.card H = 96) (a b : H)
    (v : Fin 2 → K) (hv : v ≠ 0) (x y : K)
    (ha : ((r a).map f).mulVec v = x • v)
    (hb : ((r b).map f).mulVec v = y • v) :
    r a * r b = r b * r a := by
  let c := (b*a)⁻¹ * (a*b)
  have hc : b*a*c = a*b := by dsimp [c]; group
  have hdet : (r (b*a)).det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det (show r (b*a) * r (b*a)⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel, map_one])
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hdprod : (r (b*a)).det * (r c).det = (r (b*a)).det := by
    calc
      _ = (r (b*a*c)).det := by
        rw [← Matrix.det_mul]
        exact (congrArg Matrix.det (map_mul r (b*a) c)).symm
      _ = (r (a*b)).det := by rw [hc]
      _ = (r (b*a)).det := by
        rw [map_mul r a b, map_mul r b a, Matrix.det_mul, Matrix.det_mul, mul_comm]
  have hd : (r c).det = 1 := mul_left_cancel₀ hdet (hdprod.trans (mul_one _).symm)
  have ht : (r c)^96 = 1 := by
    have h : c^96 = 1 := by simpa only [hcard] using (pow_card_eq_one (x := c))
    rw [← map_pow, h, map_one]
  have hm (g h : H) : (r (g*h)).map f = (r g).map f * (r h).map f := by
    rw [map_mul]
    ext i j
    change f ((r g * r h) i j) = ((r g).map f * (r h).map f) i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he : ((r (a*b)).map f).mulVec v = ((r (b*a)).map f).mulVec v := by
    rw [hm a b, hm b a]
    simp only [← Matrix.mulVec_mulVec, ha, hb, Matrix.mulVec_smul, smul_smul]
    rw [mul_comm x y]
  have hi : (r (b*a)⁻¹).map f * (r (b*a)).map f = 1 := by
    rw [← hm, inv_mul_cancel, map_one]
    ext i j
    simp [Matrix.one_apply]
  have he' : ((r (b*a)).map f).mulVec (((r c).map f).mulVec v) =
      ((r (b*a)).map f).mulVec v := by
    rw [Matrix.mulVec_mulVec, ← hm, hc]
    exact he
  have fix : ((r c).map f).mulVec v = v := by
    have eq := congrArg (fun z => ((r (b*a)⁻¹).map f).mulVec z) he'
    simpa only [Matrix.mulVec_mulVec, ← mul_assoc, hi, one_mul,
      Matrix.one_mulVec] using eq
  have hrc := fixed_vector_torsion f (r c) hd ht v hv fix
  calc
    r a * r b = r (a*b) := (map_mul r a b).symm
    _ = r (b*a*c) := congrArg r hc.symm
    _ = r (b*a) := by rw [map_mul, hrc, mul_one]
    _ = r b * r a := map_mul r b a

end
end PaperIII.Revised83


namespace PaperIII.Revised83
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A normal subgroup containing a nonscalar trace-zero element cannot
preserve a common line in a faithful order-96 representation. The
existence of such an element in the derived subgroup remains separate. -/
theorem no_common_line_of_normal_trace_zero {H K : Type*} [Group H]
    [Fintype H] [Field K] (f : ZMod 5 →+* K) (r : H →* Mat)
    (hr : Function.Injective r) (hcard : Fintype.card H = 96)
    (N : Subgroup H) (hN : N.Normal) (c : H) (hc : c ∈ N)
    (ns : ¬ ((r c) 1 0 = 0 ∧ (r c) 0 1 = 0 ∧ (r c) 0 0 = (r c) 1 1))
    (tc : (r c).trace = 0) (dc : (r c).det ≠ 0)
    (v : Fin 2 → K) (hv : v ≠ 0)
    (common : ∀ g ∈ N, ∃ a : K, ((r g).map f).mulVec v = a • v) :
    False := by
  obtain ⟨y,hy⟩ := common c hc
  have bound : Fintype.card H ≤ 50 := by
    apply small_of_commuting_conjugates r hr (r c) ns tc dc
    intro h
    obtain ⟨x,hx⟩ := common (h*c*h⁻¹) (hN.conj_mem c hc h)
    have eq := commute_of_common_eigenvector f r hcard (h*c*h⁻¹) c v hv x y hx hy
    rw [map_mul r (h*c) h⁻¹, map_mul r h c] at eq
    exact eq
  omega

end
end PaperIII.Revised83

namespace PaperIII.Revised83
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Scalar centering preserves the commutation relation used in the index-five argument.
theorem centered_commute (A B : Mat) (t : ZMod 5) (h : A * B = B * A) :
    (A - t • (1 : Mat)) * (B - t • (1 : Mat)) =
      (B - t • (1 : Mat)) * (A - t • (1 : Mat)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, h]
  <;> abel

end
end PaperIII.Revised83

namespace PaperIII.Cover66

-- After the Hilbert specialization isomorphism, restrict to the kernel
-- on constants before passing to the finite quotient defining the cover.
theorem specialize_over_constants {A B C H D : Type*}
    [Group A] [Group B] [Group C] [Group H] [Group D]
    (sp : A ≃* B) (a : A →* C) (b : B →* C)
    (square : ∀ x, b (sp x) = a x)
    (p : D →* a.ker) (hp : Function.Surjective p)
    (q : b.ker →* H) (hq : Function.Surjective q) :
    Function.Surjective (fun d : D =>
      q ⟨sp (p d).val, show b (sp (p d).val) = 1 from
        (square _).trans (p d).property⟩) := by
  intro h
  obtain ⟨y,rfl⟩ := hq h
  have hy : sp.symm y.val ∈ a.ker := by
    change a (sp.symm y.val) = 1
    rw [← square, sp.apply_symm_apply]
    exact y.property
  obtain ⟨d,hd⟩ := hp ⟨sp.symm y.val,hy⟩
  refine ⟨d,congrArg q (Subtype.ext ?_)⟩
  change sp (p d).val = y.val
  rw [hd]
  exact sp.apply_symm_apply _

-- Apply over an algebraic closure. No rationality assumption on W.
theorem specialize_irreducible {D H k V : Type*} [Group H] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    (geom : Subgroup H) (sp : D → H) (hs : Function.Surjective sp)
    (hi : ∀ W : Submodule k V, (∀ g ∈ geom, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule k V) (stable : ∀ d, ∀ w ∈ W, ρ (sp d) w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  apply hi W
  intro g _
  obtain ⟨d,rfl⟩ := hs g
  exact stable d

end PaperIII.Cover66


namespace PaperIII.Cover66
noncomputable section

/-- The finite Galois fixed field attached to the stabilizer of an
actual subspace of a residual representation. The field has degree
greater than one whenever the full group does not preserve the
subspace. For a specialization subgroup, invariance is equivalent to
fixing this intermediate field pointwise. This is the generic field
part of the invariant-line cover construction, not its etale spread. -/
theorem invariant_subspace_fixed_field
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V) (W : Submodule k V)
    (hm : ∃ (g : E ≃ₐ[F] E) (w : V), w ∈ W ∧ ρ g w ∉ W) :
    ∃ K : IntermediateField F E, 1 < Module.finrank F K ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔ H ≤ K.fixingSubgroup := by
  classical
  let G := E ≃ₐ[F] E
  have hmul (g h : G) (v : V) : ρ (g*h) v = ρ g (ρ h v) := by
    rw [map_mul]
    rfl
  have hone (v : V) : ρ (1 : G) v = v := by
    rw [map_one]
    rfl
  let S : Subgroup G :=
    { carrier := {g | (∀ w ∈ W, ρ g w ∈ W) ∧
        (∀ w ∈ W, ρ g⁻¹ w ∈ W)}
      one_mem' := by
        change (∀ w ∈ W, ρ (1 : G) w ∈ W) ∧
          (∀ w ∈ W, ρ (1 : G)⁻¹ w ∈ W)
        constructor
        · intro w hw
          rwa [hone]
        · intro w hw
          rwa [inv_one,hone]
      mul_mem' := by
        intro g h hg hh
        change (∀ w ∈ W, ρ g w ∈ W) ∧ (∀ w ∈ W, ρ g⁻¹ w ∈ W) at hg
        change (∀ w ∈ W, ρ h w ∈ W) ∧ (∀ w ∈ W, ρ h⁻¹ w ∈ W) at hh
        change (∀ w ∈ W, ρ (g*h) w ∈ W) ∧ (∀ w ∈ W, ρ (g*h)⁻¹ w ∈ W)
        constructor
        · intro w hw
          rw [hmul]
          exact hg.1 _ (hh.1 _ hw)
        · intro w hw
          rw [mul_inv_rev,hmul]
          exact hh.2 _ (hg.2 _ hw)
      inv_mem' := by
        intro g hg
        change (∀ w ∈ W, ρ g w ∈ W) ∧ (∀ w ∈ W, ρ g⁻¹ w ∈ W) at hg
        change (∀ w ∈ W, ρ g⁻¹ w ∈ W) ∧ (∀ w ∈ W, ρ (g⁻¹)⁻¹ w ∈ W)
        rw [inv_inv]
        exact ⟨hg.2,hg.1⟩ }
  have hs : S ≠ ⊤ := by
    intro he
    obtain ⟨g,w,hw,hbad⟩ := hm
    have hg : g ∈ S := by rw [he]; exact Subgroup.mem_top g
    change (∀ w ∈ W, ρ g w ∈ W) ∧ (∀ w ∈ W, ρ g⁻¹ w ∈ W) at hg
    exact hbad (hg.1 w hw)
  let K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    IntermediateField.fixingSubgroup_fixedField S
  have hfin : Module.finrank F K = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index E K, hK]
  have hgcard : Nat.card G = Module.finrank F E :=
    IsGalois.card_aut_eq_finrank F E
  letI : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hgcard]
    exact ne_of_gt (Module.finrank_pos (R := F) (M := E)))
  refine ⟨K, ?_, ?_⟩
  · rw [hfin]
    exact Subgroup.one_lt_index_of_ne_top hs
  · intro H
    rw [hK]
    constructor
    · intro h g hg
      change (∀ w ∈ W, ρ g w ∈ W) ∧ (∀ w ∈ W, ρ g⁻¹ w ∈ W)
      exact ⟨h g hg, h g⁻¹ (H.inv_mem hg)⟩
    · intro h g hg
      have hgs := h hg
      change (∀ w ∈ W, ρ g w ∈ W) ∧ (∀ w ∈ W, ρ g⁻¹ w ∈ W) at hgs
      exact hgs.1

end
end PaperIII.Cover66


namespace PaperIII.Cover66
noncomputable section

/-- A finite family of actual nontrivial intermediate fields detects
every subgroup on which an irreducible representation becomes reducible.
The coefficient field may be an algebraic closure: finiteness comes
from the finite Galois group, not from finiteness of the set of lines.
This is the generic-field obstruction family; its etale spread and
the specialization of its covers are separate obligations. -/
theorem finite_invariant_subspace_obstruction_fields
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (hirr : ∀ W : Submodule k V,
      (∀ g : E ≃ₐ[F] E, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, 1 < Module.finrank F K) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, H ≤ K.fixingSubgroup := by
  classical
  let G := E ≃ₐ[F] E
  let Stable (H : Subgroup G) (W : Submodule k V) :=
    ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W
  let T : Set (IntermediateField F E) :=
    {K | 1 < Module.finrank F K ∧
      ∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∀ H : Subgroup G, Stable H W ↔ H ≤ K.fixingSubgroup}
  have hgcard : Nat.card G = Module.finrank F E :=
    IsGalois.card_aut_eq_finrank F E
  letI : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hgcard]
    exact ne_of_gt (Module.finrank_pos (R := F) (M := E)))
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI : Finite (IntermediateField F E) := Finite.of_injective
    (fun K : IntermediateField F E => K.fixingSubgroup) (by
      intro K L h
      calc
        K = IntermediateField.fixedField K.fixingSubgroup :=
          (IsGalois.fixedField_fixingSubgroup K).symm
        _ = IntermediateField.fixedField L.fixingSubgroup :=
          congrArg (fun S : Subgroup G => IntermediateField.fixedField S) h
        _ = L := IsGalois.fixedField_fixingSubgroup L)
  refine ⟨T, Set.toFinite T, ?_, ?_⟩
  · intro K hK
    exact hK.1
  · intro H
    constructor
    · rintro ⟨W, hn, ht, hs⟩
      have hm : ∃ (g : G) (w : V), w ∈ W ∧ ρ g w ∉ W := by
        by_contra h
        push_neg at h
        exact (hirr W h).elim hn ht
      obtain ⟨K, hd, he⟩ := invariant_subspace_fixed_field ρ W hm
      have hK : K ∈ T := ⟨hd, W, hn, ht, he⟩
      exact ⟨K, hK, (he H).mp hs⟩
    · rintro ⟨K, hK, hfix⟩
      obtain ⟨_, W, hn, ht, he⟩ := hK
      exact ⟨W, hn, ht, (he H).mpr hfix⟩

end
end PaperIII.Cover66

namespace PaperIII.Cover66
noncomputable section

/-- Exact generic point criterion for the finite obstruction family,
with arbitrary embeddings into the fixed field of the specialization
group, not just the chosen inclusion. This proves the conjugacy step
needed for the rational-point interpretation; spreading to etale
models and specialization of the geometric cover remain separate. -/
theorem finite_obstruction_field_points
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (hirr : ∀ W : Submodule k V,
      (∀ g : E ≃ₐ[F] E, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, 1 < Module.finrank F K) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, Nonempty (K →ₐ[F] IntermediateField.fixedField H) := by
  classical
  obtain ⟨T,hfin,hd,hT⟩ := finite_invariant_subspace_obstruction_fields ρ hirr
  refine ⟨T,hfin,hd,?_⟩
  intro H
  constructor
  · intro h
    obtain ⟨K,hK,hfix⟩ := (hT H).mp h
    have hle : K ≤ IntermediateField.fixedField H := by
      intro x hx
      apply (IntermediateField.mem_fixedField_iff H x).mpr
      intro g hg
      exact (IntermediateField.mem_fixingSubgroup_iff K g).mp (hfix hg) x hx
    exact ⟨K,hK,⟨IntermediateField.inclusion hle⟩⟩
  · rintro ⟨K,hK,⟨e⟩⟩
    let G := E ≃ₐ[F] E
    let s : G := AlgEquiv.ofBijective (e.liftNormal E)
      (AlgHom.normal_bijective F E E _)
    have hcomm (x : K) : s (x : E) = (e x : E) :=
      e.liftNormal_commutes E x
    obtain ⟨W,hn,ht,hstable⟩ := (hT K.fixingSubgroup).mpr ⟨K,hK,le_rfl⟩
    have hmul (g h : G) (v : V) : ρ (g*h) v = ρ g (ρ h v) := by
      rw [map_mul]
      rfl
    have hone (v : V) : ρ (1 : G) v = v := by
      rw [map_one]
      rfl
    have hinv (v : V) : ρ s⁻¹ (ρ s v) = v := by
      rw [← hmul, inv_mul_cancel, hone]
    have hinj : Function.Injective (ρ s) := by
      intro a b he
      have hh := congrArg (fun v : V => ρ s⁻¹ v) he
      simpa only [hinv] using hh
    let W' := W.map (ρ s)
    refine ⟨W',?_,?_,?_⟩
    · intro he
      apply hn
      apply le_antisymm ?_ bot_le
      intro x hx
      have hx' : ρ s x ∈ W' := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
      rw [he,Submodule.mem_bot] at hx'
      rw [Submodule.mem_bot]
      exact hinj (hx'.trans (map_zero (ρ s)).symm)
    · intro he
      apply ht
      apply le_antisymm le_top ?_
      intro x _
      have hx' : ρ s x ∈ W' := by rw [he]; exact Submodule.mem_top
      obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp hx'
      exact (hinj heq) ▸ hy
    · intro g hg w hw
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
      have hconj : s⁻¹*g*s ∈ K.fixingSubgroup := by
        apply (IntermediateField.mem_fixingSubgroup_iff K _).mpr
        intro x hx
        have hxfix : g (s x) = s x := by
          rw [hcomm ⟨x,hx⟩]
          exact (IntermediateField.mem_fixedField_iff H _).mp
            (e ⟨x,hx⟩).property g hg
        change s.symm (g (s x)) = x
        rw [hxfix,s.symm_apply_apply]
      refine Submodule.mem_map.mpr ⟨ρ (s⁻¹*g*s) v,hstable _ hconj _ hv,?_⟩
      rw [← hmul, ← hmul]
      have heq : s * (s⁻¹*g*s) = g*s := by group
      exact congrArg (fun h : G => ρ h v) heq

end
end PaperIII.Cover66

namespace PaperIII.Cover66
noncomputable section

/-- If the geometric subgroup acts irreducibly, every field in the
actual finite obstruction family remains nontrivial after adjoining its
fixed field. This proves the nontriviality of the compositum over the
constant-field candidate; identifying that fixed field with the
geometric constants, spreading out finite etale covers, and the actual
specialization map remain separate. -/
theorem finite_obstruction_fields_geometric_nontriviality
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (D : Subgroup (E ≃ₐ[F] E))
    (hgeom : ∀ W : Submodule k V,
      (∀ g ∈ D, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, 1 < Module.finrank F K ∧
        IntermediateField.fixedField D < K ⊔ IntermediateField.fixedField D) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, H ≤ K.fixingSubgroup := by
  classical
  have hirr (W : Submodule k V)
      (hs : ∀ g : E ≃ₐ[F] E, ∀ w ∈ W, ρ g w ∈ W) :
      W = ⊥ ∨ W = ⊤ := hgeom W (fun g _ w hw => hs g w hw)
  obtain ⟨T, hfin, hd, he⟩ :=
    finite_invariant_subspace_obstruction_fields ρ hirr
  refine ⟨T, hfin, ?_, he⟩
  intro K hK
  refine ⟨hd K hK, lt_of_le_of_ne le_sup_right ?_⟩
  intro hEq
  have hle : K ≤ IntermediateField.fixedField D := by
    calc
      K ≤ K ⊔ IntermediateField.fixedField D := le_sup_left
      _ = IntermediateField.fixedField D := hEq.symm
  have hfix : D ≤ K.fixingSubgroup := by
    intro g hg
    apply (IntermediateField.mem_fixingSubgroup_iff K g).mpr
    intro x hx
    exact (IntermediateField.mem_fixedField_iff D x).mp (hle hx) g hg
  obtain ⟨W, hn, ht, hs⟩ := (he D).mpr ⟨K, hK, hfix⟩
  exact (hgeom W hs).elim hn ht

end
end PaperIII.Cover66


namespace PaperIII.Cover66
noncomputable section

/-- A single finite family of generic finite etale field algebras detects
reducibility by actual algebra embeddings, and none becomes trivial
after adjoining the fixed field of the geometric subgroup. This combines
the conjugacy-correct point criterion with geometric nontriviality for
the same family. Etale spreading over the parameter curve, its geometric
constant field identification and specialization are not asserted here. -/
theorem finite_etale_geometric_obstruction_fields
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (D : Subgroup (E ≃ₐ[F] E))
    (hgeom : ∀ W : Submodule k V,
      (∀ g ∈ D, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, Module.Finite F K ∧ Algebra.Etale F K ∧
        1 < Module.finrank F K ∧
        IntermediateField.fixedField D < K ⊔ IntermediateField.fixedField D) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, Nonempty (K →ₐ[F] IntermediateField.fixedField H) := by
  classical
  have hirr (W : Submodule k V)
      (hs : ∀ g : E ≃ₐ[F] E, ∀ w ∈ W, ρ g w ∈ W) :
      W = ⊥ ∨ W = ⊤ := hgeom W (fun g _ w hw => hs g w hw)
  obtain ⟨T, hfin, hd, he⟩ := finite_obstruction_field_points ρ hirr
  refine ⟨T, hfin, ?_, he⟩
  intro K hK
  have hf : Module.Finite F K := inferInstance
  have het : Algebra.Etale F K := by
    letI : Algebra.IsSeparable F K := inferInstance
    letI : Algebra.FiniteType F K := inferInstance
    exact ⟨Algebra.FormallyEtale.of_isSeparable F K,
      (Algebra.FinitePresentation.of_finiteType (R := F) (A := K)).mp inferInstance⟩
  refine ⟨hf, het, hd K hK, lt_of_le_of_ne le_sup_right ?_⟩
  intro hEq
  have hle : K ≤ IntermediateField.fixedField D := by
    calc
      K ≤ K ⊔ IntermediateField.fixedField D := le_sup_left
      _ = IntermediateField.fixedField D := hEq.symm
  obtain ⟨W, hn, ht, hs⟩ := (he D).mpr
    ⟨K, hK, ⟨IntermediateField.inclusion hle⟩⟩
  exact (hgeom W hs).elim hn ht

end
end PaperIII.Cover66

namespace PaperIII.Cover66
noncomputable section

/-- After scalar extension to the fixed field of the geometric subgroup,
the very same finite etale obstruction family has no rational points.
In particular a degree-one field factor of the geometric tensor algebra
would contradict geometric irreducibility by its projection. Identifying
the actual geometric subgroup and spreading to the parameter curve remain
separate. -/
theorem finite_etale_obstruction_no_geometric_points
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (D : Subgroup (E ≃ₐ[F] E))
    (hgeom : ∀ W : Submodule k V,
      (∀ g ∈ D, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, Module.Finite F K ∧ Algebra.Etale F K ∧
        1 < Module.finrank F K ∧
        IntermediateField.fixedField D < K ⊔ IntermediateField.fixedField D ∧
        ¬ Nonempty
          (TensorProduct F (IntermediateField.fixedField D) K →ₐ[IntermediateField.fixedField D]
            IntermediateField.fixedField D)) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, Nonempty (K →ₐ[F] IntermediateField.fixedField H) := by
  classical
  obtain ⟨T, hfin, hK, he⟩ := finite_etale_geometric_obstruction_fields ρ D hgeom
  refine ⟨T, hfin, ?_, he⟩
  intro K hk
  obtain ⟨hf, het, hd, hg⟩ := hK K hk
  refine ⟨hf, het, hd, hg, ?_⟩
  rintro ⟨f⟩
  let i : K →ₐ[F] IntermediateField.fixedField D :=
    (f.restrictScalars F).comp Algebra.TensorProduct.includeRight
  obtain ⟨W, hn, ht, hs⟩ := (he D).mpr ⟨K, hk, ⟨i⟩⟩
  exact (hgeom W hs).elim hn ht

end
end PaperIII.Cover66


namespace PaperIII.Cover66
noncomputable section
universe u

/-- The actual geometric tensor algebras of the finite obstruction family
decompose into finite separable field factors, each of degree greater than
one. A degree-one factor would give a rational point by projection,
contradicting the previously audited geometric irreducibility criterion.
This is the generic component-degree statement; spreading and specialization
over the parameter curve still require their own correspondence. -/
theorem finite_etale_geometric_obstruction_components
    {F : Type*} {E : Type u} {k V : Type*}
    [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (D : Subgroup (E ≃ₐ[F] E))
    (hgeom : ∀ W : Submodule k V,
      (∀ g ∈ D, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      (∀ K ∈ T, Module.Finite F K ∧ Algebra.Etale F K ∧
        1 < Module.finrank F K ∧
        (∃ (I : Type u) (_ : Finite I) (Ai : I → Type u) (_ : ∀ i, Field (Ai i))
          (_ : ∀ i, Algebra (IntermediateField.fixedField D) (Ai i))
          (_ : TensorProduct F (IntermediateField.fixedField D) K ≃ₐ[IntermediateField.fixedField D]
            Π i, Ai i),
          ∀ i, Module.Finite (IntermediateField.fixedField D) (Ai i) ∧
            Algebra.IsSeparable (IntermediateField.fixedField D) (Ai i) ∧
            1 < Module.finrank (IntermediateField.fixedField D) (Ai i))) ∧
      ∀ H : Subgroup (E ≃ₐ[F] E),
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
          ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
        ∃ K ∈ T, Nonempty (K →ₐ[F] IntermediateField.fixedField H) := by
  classical
  obtain ⟨T,hfin,hK,he⟩ := finite_etale_obstruction_no_geometric_points ρ D hgeom
  refine ⟨T,hfin,?_,he⟩
  intro K hk
  obtain ⟨hf,het,hd,_,hn⟩ := hK K hk
  refine ⟨hf,het,hd,?_⟩
  let C := IntermediateField.fixedField D
  letI : Algebra.Etale F K := het
  have het' : Algebra.Etale C (TensorProduct F C K) :=
    Algebra.Etale.baseChange F K C
  obtain ⟨I,hI,Ai,hAi,hAlg,e,hProps⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod C (TensorProduct F C K)).mp het'
  letI : ∀ i, Field (Ai i) := hAi
  letI : ∀ i, Algebra C (Ai i) := hAlg
  refine ⟨I,hI,Ai,hAi,hAlg,e,?_⟩
  intro i
  obtain ⟨hfinite,hsep⟩ := hProps i
  letI : Module.Finite C (Ai i) := hfinite
  refine ⟨hfinite,hsep,?_⟩
  have hp : 0 < Module.finrank C (Ai i) := Module.finrank_pos
  change 1 < Module.finrank C (Ai i)
  by_contra! hle
  have h1 : Module.finrank C (Ai i) = 1 :=
    Nat.le_antisymm hle (Nat.succ_le_of_lt hp)
  have hbij := (Algebra.finrank_eq_one_iff_bijective_algebraMap
    (F := C) (E := Ai i)).mp h1
  let eqv : C ≃ₐ[C] Ai i := AlgEquiv.ofBijective (Algebra.ofId C (Ai i)) hbij
  exact hn ⟨eqv.symm.toAlgHom.comp ((Pi.evalAlgHom C Ai i).comp e.toAlgHom)⟩

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- The actual monic polynomial model used in spreading the finite
obstruction fields: once the coefficients and a Bezout identity for the
derivative descend to the parameter ring, the quotient itself (without
a further localization in the fibre variable) is finite free and etale.
The generic obstruction field's primitive-element presentation and the
common base denominator must still be supplied. -/
theorem monic_bezout_finite_etale_model
    {R : Type*} [CommRing R] (f u v : R[X])
    (hf : f.Monic) (hbez : f.derivative*u + f*v = 1) :
    Module.Free R (AdjoinRoot f) ∧ Module.Finite R (AdjoinRoot f) ∧
      Algebra.Etale R (AdjoinRoot f) := by
  classical
  let P : StandardEtalePair R :=
    { f := f
      monic_f := hf
      g := 1
      cond := ⟨u,v,0,by simpa using hbez⟩ }
  let L := Localization.Away ((AdjoinRoot.mk f) (1 : R[X]))
  have hu : IsUnit ((AdjoinRoot.mk f) (1 : R[X])) := by simp
  let e : P.Ring ≃ₐ[R] L := P.equivAwayAdjoinRoot
  let i : AdjoinRoot f ≃ₐ[AdjoinRoot f] L :=
    IsLocalization.atUnit (AdjoinRoot f) L ((AdjoinRoot.mk f) (1 : R[X])) hu
  let e' : P.Ring ≃ₐ[R] AdjoinRoot f := e.trans (i.restrictScalars R).symm
  exact ⟨hf.free_adjoinRoot,hf.finite_adjoinRoot,Algebra.Etale.of_equiv e'⟩

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- A finite separable obstruction field admits an actual primitive-element
polynomial presentation together with a Bezout identity for its derivative.
This supplies the generic data for the finite free etale model. Descent of
all three polynomials to a common localization of the parameter ring is
still required. -/
theorem finite_separable_primitive_bezout_model
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    ∃ f u v : F[X], f.Monic ∧ f.derivative*u + f*v = 1 ∧
      Nonempty (AdjoinRoot f ≃ₐ[F] K) := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F K
  have hs : IsSeparable F x := Algebra.IsSeparable.isSeparable F x
  have hi : IsIntegral F x := hs.isIntegral
  have hc : IsCoprime (minpoly F x) (minpoly F x).derivative := hs
  obtain ⟨v,u,hvu⟩ := hc
  refine ⟨minpoly F x,u,v,minpoly.monic hi,?_,?_⟩
  · calc
      (minpoly F x).derivative*u + minpoly F x*v =
          v*minpoly F x + u*(minpoly F x).derivative := by ring
      _ = 1 := hvu
  · exact ⟨(IsAdjoinRoot.mkOfPrimitiveElement hi hx).adjoinRootAlgEquiv⟩

end
end PaperIII.Cover66

namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- Spread the monic primitive-element presentation and its derivative
Bezout identity to one actual principal localization of a domain.
The specified nonzero base element q is also inverted. The generic
polynomial quotient recovers the given field extension. The comparison
with the specialized Galois representation is not asserted here. -/
theorem finite_separable_principal_etale_model
    (R F K : Type*) [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (q : R) (hq : q ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ q ∣ d ∧
      ∃ j : Localization.Away d →+* F,
        Function.Injective j ∧
        (∀ r : R, j (algebraMap R (Localization.Away d) r) = algebraMap R F r) ∧
        ∃ f u v : (Localization.Away d)[X],
          f.Monic ∧ f.derivative*u + f*v = 1 ∧
          Module.Free (Localization.Away d) (AdjoinRoot f) ∧
          Module.Finite (Localization.Away d) (AdjoinRoot f) ∧
          Algebra.Etale (Localization.Away d) (AdjoinRoot f) ∧
          Nonempty (AdjoinRoot (f.map j) ≃ₐ[F] K) := by
  classical
  obtain ⟨f,u,v,hf,hbez,he⟩ := finite_separable_primitive_bezout_model F K
  let s : Finset F := f.support.image f.coeff ∪
    u.support.image u.coeff ∪ v.support.image v.coeff
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) s
  have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  let d : R := (b : R)*q
  have hd : d ≠ 0 := mul_ne_zero hb0 hq
  let A := Localization.Away d
  letI : IsDomain A := Localization.Away.isDomain hd
  have hi : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hdF : algebraMap R F d ≠ 0 := fun h => hd (hi (by simpa using h))
  let j : A →+* F := Localization.awayLift (algebraMap R F) d (isUnit_iff_ne_zero.mpr hdF)
  have hbase (r : R) : j (algebraMap R A r) = algebraMap R F r :=
    IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr hdF) r
  have hj : Function.Injective j := by
    intro x y hxy
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d (x-y)
    have hh := congrArg j ha
    rw [map_mul, map_sub, hxy, sub_self, zero_mul, hbase] at hh
    have ha0 : a = 0 := hi (by simpa using hh.symm)
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero n (IsLocalization.Away.algebraMap_isUnit (S := A) d).ne_zero))
  have hinv : j (IsLocalization.Away.invSelf (S := A) d) = (algebraMap R F d)⁻¹ := by
    apply mul_left_cancel₀ hdF
    rw [mul_inv_cancel₀ hdF]
    have hh := congrArg j (IsLocalization.Away.mul_invSelf (S := A) d)
    simpa only [map_mul, hbase, map_one] using hh
  have hmem (x : F) (hx : x ∈ s) : x ∈ j.range := by
    obtain ⟨a,ha⟩ := hb x hx
    rw [Algebra.smul_def] at ha
    refine ⟨algebraMap R A (a*q) * IsLocalization.Away.invSelf d, ?_⟩
    change j (algebraMap R A (a*q) * IsLocalization.Away.invSelf d) = x
    rw [map_mul, hbase, hinv, map_mul, ha]
    apply (mul_right_cancel₀ hdF)
    rw [mul_assoc, inv_mul_cancel₀ hdF, mul_one]
    simp only [d, map_mul]
    ring
  have hp (p : F[X]) (hp' : ∀ n ∈ p.support, p.coeff n ∈ s) :
      ∃ p' : A[X], p'.map j = p := by
    apply (Polynomial.mem_map_range j).mpr
    intro n
    by_cases hn : n ∈ p.support
    · exact hmem _ (hp' n hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact ⟨0, map_zero j⟩
  obtain ⟨f',hf'⟩ := hp f (fun n hn =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
  obtain ⟨u',hu'⟩ := hp u (fun n hn =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)))
  obtain ⟨v',hv'⟩ := hp v (fun n hn =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
  have hm : f'.Monic := (hj.monic_map_iff).mpr (by rw [hf']; exact hf)
  have hb' : f'.derivative*u' + f'*v' = 1 := by
    have hmap : (f'.derivative*u' + f'*v').map j = (1 : A[X]).map j := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        hf',hu',hv',Polynomial.map_one] using hbez
    ext n
    apply hj
    simpa only [Polynomial.coeff_map] using congrArg (fun p : F[X] => p.coeff n) hmap
  obtain ⟨hfree,hfinite,het⟩ := monic_bezout_finite_etale_model f' u' v' hm hb'
  refine ⟨d,hd,⟨(b : R),by simp [d,mul_comm]⟩,j,hj,hbase,
    f',u',v',hm,hb',hfree,hfinite,het,?_⟩
  rw [hf']
  exact he

end
end PaperIII.Cover66

namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- The principal etale model has the prescribed actual generic tensor fibre,
not just an isomorphic polynomial presentation over the fraction field. -/
theorem finite_separable_principal_etale_generic_fibre
    (R F K : Type*) [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (q : R) (hq : q ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ q ∣ d ∧
      ∃ j : Localization.Away d →+* F,
        Function.Injective j ∧
        (∀ r : R, j (algebraMap R (Localization.Away d) r) = algebraMap R F r) ∧
        ∃ f : (Localization.Away d)[X],
          f.Monic ∧ Module.Free (Localization.Away d) (AdjoinRoot f) ∧
          Module.Finite (Localization.Away d) (AdjoinRoot f) ∧
          Algebra.Etale (Localization.Away d) (AdjoinRoot f) ∧
          (letI : Algebra (Localization.Away d) F := j.toAlgebra
           Nonempty (TensorProduct (Localization.Away d) F (AdjoinRoot f)
             ≃ₐ[F] K)) := by
  classical
  obtain ⟨d,hd,hqd,j,hj,hbase,f,u,v,hm,hbez,hfree,hfinite,het,⟨eK⟩⟩ :=
    finite_separable_principal_etale_model R F K q hq
  refine ⟨d,hd,hqd,j,hj,hbase,f,hm,hfree,hfinite,het,?_⟩
  let A := Localization.Away d
  letI : Algebra A F := j.toAlgebra
  let i : A →+* TensorProduct A F A :=
    Algebra.TensorProduct.includeRight.toRingHom
  let e : TensorProduct A F A ≃ₐ[F] F :=
    Algebra.TensorProduct.rid A F F
  have hi : e.toRingHom.comp i = j := by
    apply RingHom.ext
    intro x
    change e (TensorProduct.tmul A (1 : F) x) = j x
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
    change j x * 1 = j x
    exact mul_one _
  have hf : (f.map i).map e.toRingHom = f.map j := by
    rw [Polynomial.map_map, hi]
  let e₁ := AdjoinRoot.tensorAlgEquiv (R := A) (T := F) f (f.map i) rfl
  let e₂ := AdjoinRoot.mapAlgEquiv e (f.map i) (f.map j) (by
    change Associated ((f.map i).map e.toRingHom) (f.map j)
    rw [hf] <;> exact Associated.refl _)
  exact ⟨e₁.trans (e₂.trans eK)⟩

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- At an arbitrary field-valued point of the localized base, the
actual tensor fibre of the monic obstruction model is the specialized
polynomial quotient. Its rational points are exactly the roots of the
specialized polynomial, and the derivative is nonzero at each such
root by the descended Bezout identity. This does not yet identify the
specialization of the residual Galois representation. -/
theorem etale_polynomial_specialization_fibre
    (A k : Type*) [CommRing A] [Field k] [Algebra A k]
    (f u v : A[X]) (hbez : f.derivative*u + f*v = 1) :
    Nonempty (TensorProduct A k (AdjoinRoot f) ≃ₐ[k]
      AdjoinRoot (f.map (algebraMap A k))) ∧
    Nonempty ((AdjoinRoot f →ₐ[A] k) ≃
      {x : k // Polynomial.aeval x f = 0}) ∧
    (∀ x : k, Polynomial.aeval x f = 0 →
      Polynomial.aeval x f.derivative ≠ 0) := by
  classical
  let i : A →+* TensorProduct A k A :=
    Algebra.TensorProduct.includeRight.toRingHom
  let e : TensorProduct A k A ≃ₐ[k] k :=
    Algebra.TensorProduct.rid A k k
  have hi : e.toRingHom.comp i = algebraMap A k := by
    apply RingHom.ext
    intro x
    change e (TensorProduct.tmul A (1 : k) x) = algebraMap A k x
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  have hf : (f.map i).map e.toRingHom = f.map (algebraMap A k) := by
    rw [Polynomial.map_map, hi]
  let e₁ := AdjoinRoot.tensorAlgEquiv (R := A) (T := k) f (f.map i) rfl
  let e₂ := AdjoinRoot.mapAlgEquiv e (f.map i) (f.map (algebraMap A k)) (by
    change Associated ((f.map i).map e.toRingHom) (f.map (algebraMap A k))
    rw [hf] <;> exact Associated.refl _)
  refine ⟨⟨e₁.trans e₂⟩, ?_, ?_⟩
  · refine ⟨{
      toFun := fun φ => ⟨φ (AdjoinRoot.root f), AdjoinRoot.aeval_algHom_eq_zero f φ⟩
      invFun := fun x => AdjoinRoot.liftAlgHom f (Algebra.ofId A k) x.1
        (by exact x.2)
      left_inv := ?_
      right_inv := ?_ }⟩
    · intro φ
      apply AdjoinRoot.algHom_ext
      exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId A k) _ _
    · intro x
      apply Subtype.ext
      exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId A k) _ _
  · intro x hx hz
    have h := congrArg (Polynomial.aeval x : A[X] →ₐ[A] k) hbez
    simp only [map_add, map_mul, map_one, hx, hz, zero_mul, add_zero] at h
    exact zero_ne_one h

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- Points of the specialized polynomial fibre over the actual fixed field
are exactly the geometric roots fixed by the subgroup. This identifies
the point-descent step, not the identification of the subgroup action
with the residual representation of the manuscript. -/
theorem specialized_polynomial_fixed_root_descent
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    (f : k[X]) (H : Subgroup (E ≃ₐ[k] E)) :
    Nonempty (AdjoinRoot f →ₐ[k] IntermediateField.fixedField H) ↔
      ∃ x : E, Polynomial.aeval x f = 0 ∧
        ∀ g ∈ H, g x = x := by
  classical
  let C := IntermediateField.fixedField H
  constructor
  · rintro ⟨φ⟩
    let ψ : AdjoinRoot f →ₐ[k] E := C.val.comp φ
    refine ⟨ψ (AdjoinRoot.root f), AdjoinRoot.aeval_algHom_eq_zero f ψ, ?_⟩
    exact (IntermediateField.mem_fixedField_iff H _).mp
      (φ (AdjoinRoot.root f)).property
  · rintro ⟨x,hx,hfix⟩
    let y : C := ⟨x,(IntermediateField.mem_fixedField_iff H x).mpr hfix⟩
    have hy : Polynomial.aeval y f = 0 := by
      apply Subtype.val_injective
      change ((Polynomial.aeval y f : C) : E) = (0 : E)
      rw [← IntermediateField.aeval_coe C y f]
      exact hx
    exact ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId k C) y (by exact hy)⟩

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- One fixed finite family of separable polynomial models detects
reducibility on every subgroup of the actual finite Galois image.
This is the generic obstruction criterion; identifying the Galois
image of a specialized stalk remains a separate geometric obligation. -/
theorem finite_generic_polynomial_obstruction_criterion
    {F E k V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (E ≃ₐ[F] E) V)
    (hirr : ∀ W : Submodule k V,
      (∀ g : E ≃ₐ[F] E, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T : Set (IntermediateField F E), T.Finite ∧
      ∃ f u v : T → F[X],
        (∀ i : T, 1 < Module.finrank F (i.val : IntermediateField F E) ∧
          (f i).Monic ∧ (f i).derivative * u i + f i * v i = 1 ∧
          Nonempty (AdjoinRoot (f i) ≃ₐ[F] (i.val : IntermediateField F E))) ∧
        ∀ H : Subgroup (E ≃ₐ[F] E),
          (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
            ∀ g ∈ H, ∀ w ∈ W, ρ g w ∈ W) ↔
          ∃ i : T, ∃ x : E, Polynomial.aeval x (f i) = 0 ∧
            ∀ g ∈ H, g x = x := by
  classical
  obtain ⟨T, hT, hdeg, hpoint⟩ := finite_obstruction_field_points ρ hirr
  have hmodel (i : T) : ∃ f u v : F[X],
      f.Monic ∧ f.derivative * u + f * v = 1 ∧
      Nonempty (AdjoinRoot f ≃ₐ[F] (i.val : IntermediateField F E)) := by
    letI : FiniteDimensional F (i.val : IntermediateField F E) := inferInstance
    letI : Algebra.IsSeparable F (i.val : IntermediateField F E) := inferInstance
    exact finite_separable_primitive_bezout_model F (i.val : IntermediateField F E)
  choose f u v hm hb he using hmodel
  refine ⟨T, hT, f, u, v, ?_, ?_⟩
  · intro i
    exact ⟨hdeg i.val i.property, hm i, hb i, he i⟩
  · intro H
    constructor
    · intro h
      obtain ⟨K, hK, ⟨ψ⟩⟩ := (hpoint H).mp h
      let i : T := ⟨K, hK⟩
      obtain ⟨e⟩ := he i
      exact ⟨i, (specialized_polynomial_fixed_root_descent (f i) H).mp
        ⟨ψ.comp e.toAlgHom⟩⟩
    · rintro ⟨i, x, hx, hfix⟩
      obtain ⟨φ⟩ := (specialized_polynomial_fixed_root_descent (f i) H).mpr
        ⟨x, hx, hfix⟩
      obtain ⟨e⟩ := he i
      exact (hpoint H).mpr ⟨i.val, i.property, ⟨φ.comp e.symm.toAlgHom⟩⟩

end
end PaperIII.Cover66


namespace PaperIII.Cover66
open Polynomial
noncomputable section

/-- Spread a fixed finite family of monic separable obstruction polynomials
and all their derivative Bezout identities to a single principal open.
Each resulting quotient is finite free and etale over the same ring,
and its generic polynomial is the original polynomial, not a separately
chosen primitive element. The specialized stalk action remains to be
identified with the Galois action on these models. -/
theorem finite_polynomial_family_principal_etale_model
    (R F I : Type*) [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Finite I]
    (q : R) (hq : q ≠ 0) (f u v : I → F[X])
    (hm : ∀ i, (f i).Monic)
    (hbz : ∀ i, (f i).derivative * u i + f i * v i = 1) :
    ∃ d : R, d ≠ 0 ∧ q ∣ d ∧
      ∃ j : Localization.Away d →+* F,
        Function.Injective j ∧
        (∀ r : R, j (algebraMap R (Localization.Away d) r) = algebraMap R F r) ∧
        ∃ g a b : I → (Localization.Away d)[X],
          ∀ i, (g i).map j = f i ∧ (a i).map j = u i ∧ (b i).map j = v i ∧
            (g i).Monic ∧ (g i).derivative * a i + g i * b i = 1 ∧
            Module.Free (Localization.Away d) (AdjoinRoot (g i)) ∧
            Module.Finite (Localization.Away d) (AdjoinRoot (g i)) ∧
            Algebra.Etale (Localization.Away d) (AdjoinRoot (g i)) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let s : Finset F := Finset.univ.biUnion fun i : I =>
    (f i).support.image (f i).coeff ∪
      (u i).support.image (u i).coeff ∪ (v i).support.image (v i).coeff
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) s
  have hc0 : (c : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  let d : R := (c : R)*q
  have hd : d ≠ 0 := mul_ne_zero hc0 hq
  let A := Localization.Away d
  letI : IsDomain A := Localization.Away.isDomain hd
  have hi : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hdF : algebraMap R F d ≠ 0 := fun h => hd (hi (by simpa using h))
  let j : A →+* F := Localization.awayLift (algebraMap R F) d (isUnit_iff_ne_zero.mpr hdF)
  have hbase (r : R) : j (algebraMap R A r) = algebraMap R F r :=
    IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr hdF) r
  have hj : Function.Injective j := by
    intro x y hxy
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d (x-y)
    have hh := congrArg j ha
    rw [map_mul, map_sub, hxy, sub_self, zero_mul, hbase] at hh
    have ha0 : a = 0 := hi (by simpa using hh.symm)
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero n (IsLocalization.Away.algebraMap_isUnit (S := A) d).ne_zero))
  have hinv : j (IsLocalization.Away.invSelf (S := A) d) = (algebraMap R F d)⁻¹ := by
    apply mul_left_cancel₀ hdF
    rw [mul_inv_cancel₀ hdF]
    have hh := congrArg j (IsLocalization.Away.mul_invSelf (S := A) d)
    simpa only [map_mul, hbase, map_one] using hh
  have hmem (x : F) (hx : x ∈ s) : x ∈ j.range := by
    obtain ⟨a,ha⟩ := hc x hx
    rw [Algebra.smul_def] at ha
    refine ⟨algebraMap R A (a*q) * IsLocalization.Away.invSelf d, ?_⟩
    change j (algebraMap R A (a*q) * IsLocalization.Away.invSelf d) = x
    rw [map_mul, hbase, hinv, map_mul, ha]
    apply (mul_right_cancel₀ hdF)
    rw [mul_assoc, inv_mul_cancel₀ hdF, mul_one]
    simp only [d, map_mul]
    ring
  have hp (p : F[X]) (hp' : ∀ n ∈ p.support, p.coeff n ∈ s) :
      ∃ p' : A[X], p'.map j = p := by
    apply (Polynomial.mem_map_range j).mpr
    intro n
    by_cases hn : n ∈ p.support
    · exact hmem _ (hp' n hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact ⟨0, map_zero j⟩
  have hf (i : I) : ∃ p' : A[X], p'.map j = f i := by
    apply hp
    intro n hn
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))⟩
  have hu (i : I) : ∃ p' : A[X], p'.map j = u i := by
    apply hp
    intro n hn
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))⟩
  have hv (i : I) : ∃ p' : A[X], p'.map j = v i := by
    apply hp
    intro n hn
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hn)⟩
  choose g hg using hf
  choose a ha using hu
  choose b hb using hv
  refine ⟨d,hd,⟨(c : R),by simp [d,mul_comm]⟩,j,hj,hbase,g,a,b,?_⟩
  intro i
  have hm' : (g i).Monic := (hj.monic_map_iff).mpr (by rw [hg]; exact hm i)
  have hb' : (g i).derivative * a i + g i * b i = 1 := by
    have hmap : ((g i).derivative*a i + g i*b i).map j = (1 : A[X]).map j := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        hg,ha,hb,Polynomial.map_one] using hbz i
    ext n
    apply hj
    simpa only [Polynomial.coeff_map] using congrArg (fun p : F[X] => p.coeff n) hmap
  obtain ⟨hfree,hfinite,het⟩ := monic_bezout_finite_etale_model (g i) (a i) (b i) hm' hb'
  exact ⟨hg i,ha i,hb i,hm',hb',hfree,hfinite,het⟩

end
end PaperIII.Cover66
