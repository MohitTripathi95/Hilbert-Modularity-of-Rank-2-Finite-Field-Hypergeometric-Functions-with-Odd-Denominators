import PaperIII.TrackAMonodromy
import PaperIII.ActualCyclotomicLabels
import PaperIII.CharacterReduction

/-! Track C: exact prime-to-ell residual root order and the actual
integral Levelt matrices. GPRV geometric identification is separate. -/
namespace PaperIII.ParallelMonodromy
open Matrix Polynomial LemmaMonodromy
noncomputable section

theorem primitive_root_block_reduction {R k : Type*} [CommRing R]
    [IsDomain R] [CharZero R] [Field k] (ell a d : ℕ)
    [Fact ell.Prime] [CharP k ell] [NeZero d] [NeZero (d:k)]
    (red : R →+* k) {z : R} (hz : IsPrimitiveRoot z (ell^a*d)) :
    IsPrimitiveRoot (red z) d := by
  have hell : ell.Prime := Fact.out
  have hpos : 0 < ell^a*d := Nat.mul_pos (pow_pos hell.pos _) (NeZero.pos d)
  have hpow : IsPrimitiveRoot (z^(ell^a)) d :=
    hz.pow hpos rfl
  have hgood := primitive_root_good_reduction hpow red
  have hroot := reduce_root_order red ell a d z hz.pow_eq_one
  refine ⟨hroot,?_⟩
  intro n hn
  apply hgood.dvd_of_pow_eq_one
  rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]

theorem levelt_residual_trace_obstruction {k : Type*} [Field k]
    {d : ℕ} (hd : 1 < d) (x : k) (hx : IsPrimitiveRoot x d) :
    (U0 : Matrix (Fin 2) (Fin 2) k).charpoly = (X-1)^2 ∧
    (U1 (x+x⁻¹)).charpoly = (X-1)^2 ∧
    (Uinf (x+x⁻¹)).charpoly = (X-C x)*(X-C x⁻¹) ∧
    (∀ v : Fin 2 → k, v ≠ 0 → ∀ a b : k,
      U0 *ᵥ v = a • v → U1 (x+x⁻¹) *ᵥ v = b • v → False) := by
  have hx0 := hx.ne_zero (by omega)
  have ht : x+x⁻¹ ≠ 2 := by
    intro h
    have h1 := PaperIII.trace_obstruction x hx0 h
    have ho := hx.eq_orderOf
    rw [h1,orderOf_one] at ho
    omega
  refine ⟨?_,?_,?_,fun v hv a b ha hb =>
    no_common_eigenvector _ ht v hv a b ha hb⟩
  · rw [Matrix.charpoly_fin_two]
    simp [U0,Matrix.trace_fin_two_of,Matrix.det_fin_two_of]
    ring
  · rw [Matrix.charpoly_fin_two]
    simp [U1,Matrix.trace_fin_two_of,Matrix.det_fin_two_of]
    ring
  · rw [infinity_charpoly,map_add]
    have h : C x * C x⁻¹ = (1 : Polynomial k) := by
      rw [← map_mul,mul_inv_cancel₀ hx0,map_one]
    linear_combination -h

theorem integral_levelt_block_obstruction {R k : Type*} [CommRing R]
    [IsDomain R] [CharZero R] [Field k] (ell a d : ℕ)
    [Fact ell.Prime] [CharP k ell] [NeZero d] [NeZero (d:k)]
    (hd : 1 < d) (red : R →+* k) {z w : R}
    (hz : IsPrimitiveRoot z (ell^a*d)) (hw : z*w = 1) :
    ∀ v : Fin 2 → k, v ≠ 0 → ∀ a b : k,
      ((U0 : Matrix (Fin 2) (Fin 2) R).map red) *ᵥ v = a • v →
      ((U1 (z+w)).map red) *ᵥ v = b • v → False := by
  have hp := primitive_root_block_reduction ell a d red hz
  have hmul : red z * red w = 1 := by rw [← map_mul,hw,map_one]
  have hinv : red w = (red z)⁻¹ := by
    apply mul_left_cancel₀ (hp.ne_zero (by omega))
    rw [hmul,mul_inv_cancel₀ (hp.ne_zero (by omega))]
  obtain ⟨h0,h1,_⟩ := coefficient_map red (z+w)
  rw [h0,h1,map_add,hinv]
  exact (levelt_residual_trace_obstruction hd (red z) hp).2.2.2

end
end PaperIII.ParallelMonodromy
