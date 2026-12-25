import PaperIII.RevisedProof83

namespace PaperIII.Revised83
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- A determinant-one matrix fixing a nonzero vector over any extension
-- is unipotent. The order bound kills this unipotent in characteristic 5.
theorem fixed_vector_torsion {K : Type*} [Field K] (f : ZMod 5 →+* K)
    (T : Mat) (hd : T.det = 1) (ht : T^96 = 1)
    (v : Fin 2 → K) (hv : v ≠ 0) (fix : (T.map f).mulVec v = v) : T = 1 := by
  have a := congrFun fix 0
  have b := congrFun fix 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply] at a b
  have d := congrArg f hd
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_one] at d
  have tr : T 0 0 + T 1 1 = 2 := by
    apply f.injective
    rw [map_add,map_ofNat]
    apply sub_eq_zero.mp
    by_cases h : v 0 = 0
    · have hn : v 1 ≠ 0 := by
        intro e
        apply hv
        ext i
        fin_cases i <;> simp [h,e]
      apply mul_right_cancel₀ hn
      rw [zero_mul]
      linear_combination v 1 * d + f (T 1 0) * a - (f (T 0 0) - 1) * b
    · apply mul_right_cancel₀ h
      rw [zero_mul]
      linear_combination v 0 * d - (f (T 1 1) - 1) * a + f (T 0 1) * b
  rw [Matrix.det_fin_two] at hd
  have sq : (T - 1)^2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    · linear_combination T 0 0 * tr - hd
    · linear_combination T 0 1 * tr
    · linear_combination T 1 0 * tr
    · linear_combination T 1 1 * tr - hd
  have pow (n : ℕ) : T ^ n = 1 + n • (T - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (T - 1) * T = T - 1 := by
        rw [pow_two,mul_sub,mul_one,sub_eq_zero] at sq
        exact sq
      rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,he,succ_nsmul]
      abel
  have hf : T^5 = 1 := by
    rw [pow, ← Nat.cast_smul_eq_nsmul (ZMod 5)]
    have hz : ((5 : ℕ) : ZMod 5) = 0 := by decide
    rw [hz, zero_smul, add_zero]
  have hh : T^96 = T := by
    rw [show (96 : ℕ) = 5*19+1 by decide,pow_succ,pow_mul,hf,one_pow,one_mul]
  exact hh.symm.trans ht
end
end PaperIII.Revised83
