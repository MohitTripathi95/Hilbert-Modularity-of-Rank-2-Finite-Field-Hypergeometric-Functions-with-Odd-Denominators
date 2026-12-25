import PaperIII.RevisedProof83

namespace PaperIII.Revised83
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- A nonscalar two by two matrix is cyclic. Its centralizer is the
-- two-dimensional algebra spanned by the identity and the matrix.
theorem centralizer_affine (C D : Mat)
    (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1))
    (comm : D * C = C * D) :
    ∃ a b : ZMod 5, D = a • (1 : Mat) + b • C := by
  obtain ⟨v,span⟩ := cyclic_vector C ns
  obtain ⟨a,b,hab⟩ := span (D.mulVec v)
  refine ⟨a,b,?_⟩
  have cv : D.mulVec (C.mulVec v) = C.mulVec (D.mulVec v) := by
    rw [Matrix.mulVec_mulVec,comm,Matrix.mulVec_mulVec]
  have hv : D.mulVec v = (a • (1 : Mat) + b • C).mulVec v := by
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hab]
  have hw : D.mulVec (C.mulVec v) =
      (a • (1 : Mat) + b • C).mulVec (C.mulVec v) := by
    rw [cv,hab]
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.add_mulVec,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x,y,hxy⟩ := span (Pi.single i 1)
  rw [hxy]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hv,hw]

theorem commuting_conjugate_sign (C D : Mat)
    (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1))
    (tc : C.trace = 0) (td : D.trace = 0)
    (dc : C.det ≠ 0) (dd : D.det = C.det)
    (comm : D * C = C * D) : D = C ∨ D = -C := by
  obtain ⟨a,b,rfl⟩ := centralizer_affine C D ns comm
  have ha : a = 0 := by
    rw [Matrix.trace_fin_two] at tc
    simp only [Matrix.trace_fin_two,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul] at td
    exact (mul_eq_zero.mp (show (2 : ZMod 5) * a = 0 by
      linear_combination td - b * tc)).resolve_left (by decide)
  rw [ha,zero_smul,zero_add] at dd ⊢
  have hb : (b-1)*(b+1) = 0 := by
    apply (mul_eq_zero.mp (show ((b-1)*(b+1))*C.det = 0 by
      simp only [Matrix.det_fin_two,Matrix.smul_apply,smul_eq_mul] at dd ⊢
      linear_combination dd)).resolve_right dc
  rcases mul_eq_zero.mp hb with e | e
  · left
    rw [sub_eq_zero.mp e,one_smul]
  · right
    rw [show b = -1 from eq_neg_of_add_eq_zero_left e,neg_smul,one_smul]

-- Conjugation by every group element transports the same characteristic
-- polynomial. Commutativity of the conjugates forces the sign alternative.
theorem small_of_commuting_conjugates {H : Type*} [Group H] [Fintype H]
    (r : H →* Mat) (hr : Function.Injective r) (C : Mat)
    (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1))
    (tc : C.trace = 0) (dc : C.det ≠ 0)
    (comm : ∀ h, (r h * C * r h⁻¹) * C = C * (r h * C * r h⁻¹)) :
    Fintype.card H ≤ 50 := by
  obtain ⟨v,span⟩ := cyclic_vector C ns
  apply pair_bound r hr C v span
  intro h
  have hi : r h⁻¹ * r h = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have ht : (r h * C * r h⁻¹).trace = 0 := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hi,one_mul,tc]
  have hd : (r h * C * r h⁻¹).det = C.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm (r h).det,
      mul_assoc,← Matrix.det_mul,← map_mul,mul_inv_cancel,map_one,Matrix.det_one,mul_one]
  have he := commuting_conjugate_sign C _ ns tc ht dc hd (comm h)
  have back : r h * C * r h⁻¹ * r h = r h * C := by rw [mul_assoc,hi,mul_one]
  rcases he with e | e
  · left
    rw [e] at back
    exact back.symm
  · right
    rw [e,neg_mul] at back
    exact back.symm
end
end PaperIII.Revised83
