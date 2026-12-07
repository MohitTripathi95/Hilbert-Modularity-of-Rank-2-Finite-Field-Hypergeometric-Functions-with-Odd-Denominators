import PaperIII.AbsoluteRankTwoSchur
import PaperIII.GeneralBlock

/-! Track D: manuscript propositions 66 and 78. -/
namespace PaperIII.ParallelElementary
open Matrix AbsoluteRankTwoSchur
noncomputable section

theorem commutator_common_eigenline_det_zero {k : Type*} [Field k]
    (A B : Matrix (Fin 2) (Fin 2) k) (v : Fin 2 → k) (hv : v ≠ 0)
    (a b : k) (ha : A *ᵥ v = a • v) (hb : B *ᵥ v = b • v) :
    (A*B-B*A).det = 0 := by
  have hz : (A*B-B*A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      ha,hb,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,hb,smul_smul,smul_smul,mul_comm b a,sub_self]
  by_contra h
  have hu : IsUnit (A*B-B*A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply hv
  apply hi
  simpa using hz

theorem matrix_certificate_absolute_irreducible {k G : Type*} [Field k] [Group G]
    (r : G →* Matrix (Fin 2) (Fin 2) k) (sigma tau : G)
    (h : (r sigma*r tau-r tau*r sigma).det ≠ 0) :
    AbsolutelyIrreducible r := by
  unfold AbsolutelyIrreducible
  apply no_eigenline_irreducible
  intro v hv he
  obtain ⟨a,ha⟩ := he sigma
  obtain ⟨b,hb⟩ := he tau
  let f := algebraMap k (AlgebraicClosure k)
  have hz := commutator_common_eigenline_det_zero
    ((r sigma).map f) ((r tau).map f) v hv a b ha hb
  have hd : ((r sigma*r tau-r tau*r sigma).map f).det = 0 := by
    rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul]
    · exact hz
    · exact map_sub f
  have hm : ((r sigma*r tau-r tau*r sigma).map f).det =
      f (r sigma*r tau-r tau*r sigma).det := by
    simp [Matrix.det_fin_two,Matrix.map_apply]
  rw [hm] at hd
  exact h (f.injective (by simpa only [map_zero] using hd))

/-- Exact block arithmetic for integer numerators (not only positive
representatives). The witness c gives membership in Z[1/ell]. -/
theorem exact_block_arithmetic (ell f d : ℕ) (m b : ℤ)
    (hell : ell.Prime) (hd : 0 < d)
    (h : (ell:ℤ)^f*b ≡ m [ZMOD (d:ℤ)]) :
    ∃ c : ℤ, (m:ℚ)/((ell:ℚ)^f*d)-(b:ℚ)/d = (c:ℚ)/(ell:ℚ)^f ∧
      (1-(m:ℚ)/((ell:ℚ)^f*d))-(1-(b:ℚ)/d) = -(c:ℚ)/(ell:ℚ)^f := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp h
  have hc' : (m:ℚ)-(ell:ℚ)^f*b = (c:ℚ)*d := by
    exact_mod_cast (show m-(ell:ℤ)^f*b = c*(d:ℤ) by linarith)
  have hL : (ell:ℚ)^f ≠ 0 := pow_ne_zero _ (by exact_mod_cast hell.ne_zero)
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he := PaperIII.block_parameter_difference ((ell:ℚ)^f) d m b c hL hd' hc'
  refine ⟨c,he,?_⟩
  rw [neg_div]
  linarith

end
end PaperIII.ParallelElementary
