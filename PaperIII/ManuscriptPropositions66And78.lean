import PaperIII.ParallelElementary
import PaperIII.AbsoluteGaloisQuotients

/-! Final statement-level specializations of propositions 66 and 78.
The algebraic proof of proposition 66 requires neither continuity nor
an arithmetic density hypothesis: it applies to arbitrary elements
of the actual absolute Galois group. The block arithmetic is for
integer numerators, not just positive representatives. -/
namespace PaperIII.ManuscriptPropositions66And78
open Matrix
noncomputable section

/-- Proposition 66 over the actual absolute Galois group and the
actual algebraic closure of the prime field. The matrices are in a
single representation, hence one common basis. -/
theorem proposition66 {F : Type*} [Field F] [NumberField F]
    (ell : ℕ) [Fact ell.Prime]
    (r : AbsoluteGaloisQuotients.AbsGal F →*
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod ell)))
    (h : ∃ sigma tau, (r sigma*r tau-r tau*r sigma).det ≠ 0) :
    AbsoluteRankTwoSchur.AbsolutelyIrreducible r := by
  obtain ⟨sigma,tau,ht⟩ := h
  exact ParallelElementary.matrix_certificate_absolute_irreducible r sigma tau ht

/-- A literal Z[1/ell] subring of Q: generated over the integers by
the inverse of ell. -/
def primeLocalization (ell : ℕ) : Subring ℚ :=
  Subring.closure ({(ell:ℚ)⁻¹} : Set ℚ)

theorem integer_div_prime_power_mem (ell f : ℕ) (c : ℤ) :
    (c:ℚ)/(ell:ℚ)^f ∈ primeLocalization ell := by
  have hi : (ell:ℚ)⁻¹ ∈ primeLocalization ell :=
    Subring.subset_closure (Set.mem_singleton _)
  rw [div_eq_mul_inv, ← inv_pow]
  exact (primeLocalization ell).mul_mem
    ((primeLocalization ell).intCast_mem c) (pow_mem hi f)

/-- Proposition 78, with the exact middle rational expression and
membership in Z[1/ell]. The proof is stronger than stated: it only
requires nonzero positive denominators, not primality, coprimality
or oddness. The same exponent witnesses both upper parameters. -/
theorem proposition78 (N ell f d : ℕ) (m b : ℤ)
    (hell : 0 < ell) (hd : 0 < d)
    (hN : N = ell^f*d)
    (h : (ell:ℤ)^f*b ≡ m [ZMOD (d:ℤ)]) :
    (m:ℚ)/N-(b:ℚ)/d =
      ((m:ℚ)-(ell:ℚ)^f*b)/((ell:ℚ)^f*d) ∧
    (m:ℚ)/N-(b:ℚ)/d ∈ primeLocalization ell ∧
    ∃ c : ℤ,
      (m:ℚ)/N-(b:ℚ)/d = (c:ℚ)/(ell:ℚ)^f ∧
      (1-(m:ℚ)/N)-(1-(b:ℚ)/d) = -(c:ℚ)/(ell:ℚ)^f := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp h
  have hc' : (m:ℚ)-(ell:ℚ)^f*b = (c:ℚ)*d := by
    exact_mod_cast (show m-(ell:ℤ)^f*b = c*(d:ℤ) by linarith)
  have hL : (ell:ℚ)^f ≠ 0 := pow_ne_zero _ (by exact_mod_cast hell.ne')
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : (N:ℚ) = (ell:ℚ)^f*d := by exact_mod_cast hN
  have he : (m:ℚ)/N-(b:ℚ)/d = (c:ℚ)/(ell:ℚ)^f := by
    rw [hcast]
    exact PaperIII.block_parameter_difference ((ell:ℚ)^f) d m b c hL hd' hc'
  refine ⟨?_,?_,c,he,?_⟩
  · rw [hcast]
    field_simp
    <;> ring
  · rw [he]
    exact integer_div_prime_power_mem ell f c
  · rw [neg_div]
    linarith

end
end PaperIII.ManuscriptPropositions66And78
