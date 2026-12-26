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
