import PaperIII.FiniteFieldDescentAssembly
import PaperIII.TrackBNormalization
import PaperIII.ArithmeticContinuityAndTwists
/-! Lemma 48: exact degree of the actual real cyclotomic field,
finite residue-field arithmetic, and trace-field realization by
the certified finite-field descent theorem. The geometric GPRV
descent and actual prime/residue field identification remain open. -/
namespace PaperIII.LevelFiveDescent
open Matrix ManuscriptFields
noncomputable section

theorem level_five_real_degree : Module.finrank ℚ (real 5) = 2 := by
  letI := realAlgebra 5
  have ht : IsScalarTower ℚ (real 5) (full 5) := IsScalarTower.of_algebraMap_eq' rfl
  letI := ht
  have hfull : Module.finrank ℚ (full 5) = 4 := by
    rw [IsCyclotomicExtension.finrank (full 5) (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))]
    decide
  have hreal := quadratic_degree 5 (by decide)
  have hh := Module.finrank_mul_finrank ℚ (real 5) (full 5)
  rw [hfull,hreal] at hh
  omega

theorem level_five_trace_sqrt : (2 * (zeta 5 + (zeta 5)⁻¹) + 1)^2 = (5:Qbar) := by
  have h := TrackBNormalization.fifth_root_trace_quadratic (zeta_primitive 5)
  linear_combination 4*h

theorem quadratic_mod_three_no_root (x : ZMod 3) : x^2 + 1 ≠ 0 := by
  fin_cases x <;> decide

theorem trace_quadratic_mod_three_no_root (x : ZMod 3) : x^2 + x - 1 ≠ 0 := by
  fin_cases x <;> decide

theorem residue_card_three_or_nine {k : Type*} [Field k] [Finite k] [Algebra (ZMod 3) k]
    (hd : Module.finrank (ZMod 3) k ∣ 2) : Nat.card k = 3 ∨ Nat.card k = 9 := by
  have hp : 0 < Module.finrank (ZMod 3) k := Module.finrank_pos
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have h : Module.finrank (ZMod 3) k = 1 ∨ Module.finrank (ZMod 3) k = 2 := by omega
  have hpow : Nat.card k = Nat.card (ZMod 3) ^ Module.finrank (ZMod 3) k :=
    Module.natCard_eq_pow_finrank
  rw [hpow]
  have hcard : Nat.card (ZMod 3) = 3 := by simp
  rw [hcard]
  rcases h with h | h <;> simp [h]

theorem trace_field_from_dense_frobenius {G K L : Type*} [Group G] [TopologicalSpace G]
    [Field K] [Field L] [Algebra K L] [Fintype K]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : G →* Matrix (Fin 2) (Fin 2) L) (hr : Continuous r)
    (S : Set G) (hS : Dense (DenseFrobeniusPromotion.conjugates S))
    (ht : ∀ g ∈ S, ∃ t : K, algebraMap K L t = (r g).trace) :
    ∀ g, ∃ t : K, algebraMap K L t = (r g).trace := by
  let A : Set L := Set.range (algebraMap K L)
  have hA : IsClosed A := (Set.finite_range (algebraMap K L)).isClosed
  have hc : IsClosed ((fun g => (r g).trace) ⁻¹' A) :=
    hA.preimage (ArithmeticContinuityAndTwists.continuous_matrix_trace r hr)
  have hsub : DenseFrobeniusPromotion.conjugates S ⊆ (fun g => (r g).trace) ⁻¹' A := by
    rintro g ⟨f,hf,h,rfl⟩
    change (r (h*f*h⁻¹)).trace ∈ A
    rw [matrix_rep_trace_conj r f h]
    exact ht f hf
  intro g
  exact closure_minimal hsub hc (hS g)

theorem level_five_residual_model {G K L : Type*} [Group G] [TopologicalSpace G]
    [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    [FiniteDimensional K L] [IsGalois K L]
    [TopologicalSpace L] [T2Space L] [ContinuousAdd L]
    (r : G →* Matrix (Fin 2) (Fin 2) L) (hr : Continuous r)
    (h2 : (2:K) ≠ 0) (ha : AbsoluteRankTwoSchur.AbsolutelyIrreducible r)
    (S : Set G) (hS : Dense (DenseFrobeniusPromotion.conjugates S))
    (ht : ∀ g ∈ S, ∃ t : K, algebraMap K L t = (r g).trace) :
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L)) (s : G →* Matrix (Fin 2) (Fin 2) K),
      ∀ g, (s g).map (algebraMap K L) = LinearMap.toMatrix B B (FinalOddness.matrixRep r g) :=
  FiniteFieldDescentAssembly.finite_trace_field_descent r h2 ha
    (trace_field_from_dense_frobenius r hr S hS ht)

end
end PaperIII.LevelFiveDescent
