import PaperIII.Track01
import Mathlib

namespace PaperIII.Revised83
open scoped commutatorElement
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def ScalarShape (A : Mat) : Prop :=
  A 1 0 = 0 ∧ A 0 1 = 0 ∧ A 0 0 = A 1 1

theorem scalar_eq {A : Mat} (h : ScalarShape A) :
    A = A 0 0 • (1 : Mat) := by
  obtain ⟨x,y,z⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,x,y,z]

-- Centre an arbitrary nonscalar element. If the centred matrix were
-- singular it would square to zero and the fifth power would be scalar.
theorem centered_det (A : Mat) (p : A^96 = 1) (ns : ¬ ScalarShape A)
    (t : ZMod 5) (tc : (A - t • (1 : Mat)).trace = 0) :
    (A - t • (1 : Mat)).det ≠ 0 := by
  let C := A - t • (1 : Mat)
  intro hd
  change C.det = 0 at hd
  change C.trace = 0 at tc
  rw [Matrix.trace_fin_two] at tc
  rw [Matrix.det_fin_two] at hd
  have sq : C^2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination C 0 0 * tc - hd
    · linear_combination C 0 1 * tc
    · linear_combination C 1 0 * tc
    · linear_combination C 1 1 * tc - hd
  have h5 : C^5 = 0 := by
    calc
      C^5 = C^2 * C^3 := pow_add C 2 3
      _ = 0 := by rw [sq, zero_mul]
  have hc : Commute C (t • (1 : Mat)) := by
    show C * (t • (1 : Mat)) = (t • (1 : Mat)) * C
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have he : C + t • (1 : Mat) = A := sub_add_cancel _ _
  have hf := add_pow_char_of_commute 5 hc
  rw [he,h5,zero_add,smul_pow,one_pow] at hf
  have h95 : A^95 = (t^5)^19 • (1 : Mat) := by
    rw [show (95:ℕ) = 5*19 by decide,pow_mul,hf,smul_pow,one_pow]
  have hA : A = A^5 * (A^95)^4 := by
    rw [← pow_mul,← pow_add,show (5+95*4:ℕ) = 96*4+1 by decide,pow_succ,pow_mul,p,one_pow,one_mul]
  rw [hf,h95,smul_pow,one_pow,smul_mul_assoc,mul_smul_comm,one_mul] at hA
  apply ns
  rw [hA]
  simp [ScalarShape,Matrix.one_apply]

theorem small_of_nonscalar {H : Type*} [Group H] [Fintype H]
    (r : H →* Mat) (hr : Function.Injective r) (hcard : Fintype.card H = 96)
    (a : H) (ns : ¬ ScalarShape (r a))
    (hc : ∀ g : H, r (g*a*g⁻¹) * r a = r a * r (g*a*g⁻¹)) : False := by
  let t := (r a).trace / 2
  let C := r a - t • (1 : Mat)
  have ht : C.trace = 0 := by
    change (r a - t • (1 : Mat)).trace = 0
    simp only [Matrix.trace_fin_two,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,t]
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    field_simp
    <;> ring
  have hn : ¬ ScalarShape C := by
    intro h
    apply ns
    simpa [ScalarShape,C,Matrix.one_apply] using h
  have hp : (r a)^96 = 1 := by
    have e : a^96 = 1 := by simpa only [hcard] using (pow_card_eq_one (x := a))
    rw [← map_pow,e,map_one]
  have hd := centered_det (r a) hp ns t ht
  have bound : Fintype.card H ≤ 50 := by
    apply small_of_commuting_conjugates r hr C hn ht hd
    intro g
    have eq : r g * C * r g⁻¹ = r (g*a*g⁻¹) - t • (1 : Mat) := by
      unfold C
      rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,← map_mul,
        ← map_mul,← map_mul,mul_inv_cancel,map_one]
    rw [eq]
    unfold C
    exact centered_commute (r (g*a*g⁻¹)) (r a) t (hc g)
  omega

theorem derived_no_line {H K : Type*} [Group H] [Fintype H] [Field K]
    (f : ZMod 5 →+* K) (r : H →* Mat) (hr : Function.Injective r)
    (hcard : Fintype.card H = 96) (v : Fin 2 → K) (hv : v ≠ 0)
    (line : ∀ g ∈ commutator H, ∃ x : K, ((r g).map f).mulVec v = x • v) : False := by
  by_cases h : ∀ c ∈ commutator H, ScalarShape (r c)
  · have hex : ∃ a : H, ¬ ScalarShape (r a) := by
      by_contra! all
      have inj : Function.Injective (fun a : H => r a 0 0) := by
        intro a b e
        apply hr
        exact (scalar_eq (all a)).trans ((congrArg (fun z : ZMod 5 => z • (1 : Mat)) e).trans
          (scalar_eq (all b)).symm)
      have bound := Fintype.card_le_of_injective _ inj
      rw [hcard,ZMod.card] at bound
      omega
    obtain ⟨a,ha⟩ := hex
    apply small_of_nonscalar r hr hcard a ha
    intro g
    have hm : ⁅g,a⁆ ∈ commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top a)
    have he : g*a*g⁻¹ = ⁅g,a⁆ * a := by simp [commutatorElement_def,mul_assoc]
    rw [he,map_mul r ⁅g,a⁆ a,scalar_eq (h _ hm)]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul]
  · push Not at h
    obtain ⟨a,ha,ns⟩ := h
    apply small_of_nonscalar r hr hcard a ns
    intro g
    obtain ⟨x,hx⟩ := line (g*a*g⁻¹) ((inferInstance : (commutator H).Normal).conj_mem a ha g)
    obtain ⟨y,hy⟩ := line a ha
    exact commute_of_common_eigenvector f r hcard (g*a*g⁻¹) a v hv x y hx hy

set_option maxRecDepth 4096 in
theorem index_five_absolute {K : Type*} [Field K] (f : ZMod 5 →+* K)
    (H : Subgroup Matˣ) (hi : H.index = 5)
    (U : Submodule K (Fin 2 → K))
    (stable : ∀ g ∈ commutator H, ∀ w ∈ U,
      (((g : Matˣ) : Mat).map f).mulVec w ∈ U) : U = ⊥ ∨ U = ⊤ := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  have card : Fintype.card H = 96 := by
    have e := H.card_mul_index
    have hg : Nat.card Matˣ = 480 := by
      calc
        Nat.card Matˣ = ∏ i : Fin 2, (Fintype.card (ZMod 5) ^ 2 - Fintype.card (ZMod 5) ^ (i : ℕ)) :=
          Matrix.card_GL_field (𝔽 := ZMod 5) 2
        _ = 480 := by rw [Fin.prod_univ_two, ZMod.card]; decide
    rw [hi,hg,Nat.card_eq_fintype_card] at e
    omega
  let r : H →* Mat := (Units.coeHom Mat).comp H.subtype
  have hr : Function.Injective r := by
    intro a b e
    exact Subtype.ext (Units.ext e)
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  by_contra ht
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have lt := Submodule.finrank_lt ht
  have dim : Module.finrank K (Fin 2 → K) = 2 := by simp
  have he : Submodule.span K {v} = U := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    rw [finrank_span_singleton (K := K) hne]
    omega
  apply derived_no_line f r hr card v hne
  intro g hg
  have hh := stable g hg v hv
  rw [← he,Submodule.mem_span_singleton] at hh
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,hx.symm⟩

end
end PaperIII.Revised83
