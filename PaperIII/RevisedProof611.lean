import PaperIII.Track01

namespace PaperIII.Revised611
variable {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

def root (A : Mat) (t : K) := t^2 - A.trace*t + A.det = 0

theorem no_common_line (k : Subfield K) (A B : Mat)
    (ht : B.trace ∈ k) (hp : (A * B).trace ∈ k)
    {a b : K} (ha : a ∈ k) (hb : b ∈ k) (hab : a ≠ b)
    (hs : A.trace = a+b) (hd : A.det = a*b)
    (hn : ∀ t ∈ k, ¬ root B t)
    (v : Fin 2 → K) (hv : v ≠ 0) (x y : K)
    (hx : A.mulVec v = x • v) (hy : B.mulVec v = y • v) : False := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have g0 := congrFun hy 0
  have g1 := congrFun hy 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at h0 h1 g0 g1
  have facts : root A x ∧ root B y ∧
      (A*B).trace = x*y + (A.trace-x)*(B.trace-y) := by
    simp only [root, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    by_cases h : v 0 = 0
    · have hh : v 1 ≠ 0 := by
        intro he
        apply hv
        ext i
        fin_cases i <;> simp [h,he]
      simp only [h, mul_zero, zero_add] at h0 h1 g0 g1
      have az := (mul_eq_zero.mp h0).resolve_right hh
      have bz := (mul_eq_zero.mp g0).resolve_right hh
      have ax := mul_right_cancel₀ hh h1
      have byy := mul_right_cancel₀ hh g1
      rw [← ax, ← byy, az, bz]
      constructor
      · ring
      constructor <;> ring
    · have ax : A 0 0 = x - A 0 1 * v 1 / v 0 := by
        apply mul_right_cancel₀ h
        rw [sub_mul, div_mul_cancel₀ _ h]
        linear_combination h0
      have byy : B 0 0 = y - B 0 1 * v 1 / v 0 := by
        apply mul_right_cancel₀ h
        rw [sub_mul, div_mul_cancel₀ _ h]
        linear_combination g0
      have cx : A 1 0 = (x*v 1 - A 1 1*v 1) / v 0 :=
        (eq_div_iff h).2 (by linear_combination h1)
      have cy : B 1 0 = (y*v 1 - B 1 1*v 1) / v 0 :=
        (eq_div_iff h).2 (by linear_combination g1)
      rw [ax,byy,cx,cy]
      refine ⟨?_,?_,?_⟩ <;> ring
  obtain ⟨hx',hy',ht'⟩ := facts
  have hh : (x-a)*(x-b) = 0 := by
    unfold root at hx'
    rw [hs,hd] at hx'
    linear_combination hx'
  refine hn y ?_ hy'
  have hz : y + (B.trace-y) ∈ k := by simpa using ht
  rw [ht', hs] at hp
  rcases mul_eq_zero.mp hh with e|e
  · rw [sub_eq_zero.mp e, add_sub_cancel_left] at hp
    exact (TenTracks.trace_pair_mem k ha hb hab hz hp).1
  · rw [sub_eq_zero.mp e, add_sub_cancel_right] at hp
    exact (TenTracks.trace_pair_mem k hb ha hab.symm hz hp).1

theorem irreducible {G : Type*} [Group G] (k : Subfield K) (r : G →* Mat)
    (tr : ∀ j, (r j).trace ∈ k) (g h : G)
    {a b : K} (ha : a ∈ k) (hb : b ∈ k) (hab : a ≠ b)
    (hs : (r g).trace = a+b) (hd : (r g).det = a*b)
    (hn : ∀ t ∈ k, ¬ root (r h) t)
    (U : Submodule K (Fin 2 → K))
    (stable : ∀ j : G, ∀ w ∈ U, (r j).mulVec w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbott : U = ⊥
  · exact Or.inl hbott
  right
  by_contra htop
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbott
  have lt := Submodule.finrank_lt htop
  have dim : Module.finrank K (Fin 2 → K) = 2 := by simp
  have he : Submodule.span K {v} = U := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    rw [finrank_span_singleton (K := K) hne]
    omega
  have eigen (j : G) : ∃ x : K, (r j).mulVec v = x • v := by
    have hh := stable j v hv
    rw [← he,Submodule.mem_span_singleton] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,hx.symm⟩
  obtain ⟨x,hx⟩ := eigen g
  obtain ⟨y,hy⟩ := eigen h
  exact no_common_line k (r g) (r h) (tr h) (by simpa only [map_mul] using tr (g*h))
    ha hb hab hs hd hn v hne x y hx hy

end PaperIII.Revised611
