import PaperIII.Manuscript15IntegralTriple
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! Actual named-prime version of Proposition 79. Reuse the verified
integral Levelt obstruction; do not repeat the root-order proof. -/
namespace PaperIII.Manuscript79PrimeReduction
open NumberField ManuscriptFields Matrix Polynomial LemmaMonodromy
open ActualIntegralLevelt Manuscript15IntegralTriple
noncomputable section
attribute [local instance] Ideal.Quotient.field

local instance realFullAlgebra (N : ℕ) [NeZero N] : Algebra (real N) (full N) :=
  (IntermediateField.inclusion (real_le_full N)).toAlgebra

theorem real_integer_trace_map (N m : ℕ) [NeZero N] :
    algebraMap (𝓞 (real N)) (𝓞 (full N)) (realTraceInteger N m) =
      integerTrace N m := by
  apply NumberField.RingOfIntegers.ext
  rfl

theorem maximal_prime_extension (N : ℕ) [NeZero N]
    (p : Ideal (𝓞 (real N))) [p.IsMaximal] :
    ∃ q : Ideal (𝓞 (full N)), q.IsMaximal ∧ q.LiesOver p :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral p

def residueEmbedding (N : ℕ) [NeZero N]
    (p : Ideal (𝓞 (real N))) (q : Ideal (𝓞 (full N))) [q.LiesOver p] :
    (𝓞 (real N) ⧸ p) →+* (𝓞 (full N) ⧸ q) :=
  Ideal.quotientMap q (algebraMap (𝓞 (real N)) (𝓞 (full N)))
    (by
      change p ≤ q.under (𝓞 (real N))
      exact (Ideal.over_def q p).le)

theorem residue_embedding_injective (N : ℕ) [NeZero N]
    (p : Ideal (𝓞 (real N))) [p.IsMaximal]
    (q : Ideal (𝓞 (full N))) [q.IsMaximal] [q.LiesOver p] :
    Function.Injective (residueEmbedding N p q) :=
  (residueEmbedding N p q).injective

theorem reduction_commutes (N : ℕ) [NeZero N]
    (p : Ideal (𝓞 (real N))) (q : Ideal (𝓞 (full N))) [q.LiesOver p] :
    (residueEmbedding N p q).comp (Ideal.Quotient.mk p) =
      (Ideal.Quotient.mk q).comp (algebraMap (𝓞 (real N)) (𝓞 (full N))) := by
  ext x
  rfl

theorem actual_prime_obstruction (ell f d m : ℕ) [Fact ell.Prime]
    (hd : 1 < d) (hc : ell.Coprime d) [NeZero (ell^f*d)]
    (hm : m.Coprime (ell^f*d))
    (p : Ideal (𝓞 (real (ell^f*d)))) [p.IsMaximal]
    (hp : (ell : 𝓞 (real (ell^f*d))) ∈ p)
    (q : Ideal (𝓞 (full (ell^f*d)))) [q.IsMaximal] [q.LiesOver p] :
    let N := ell^f*d
    let k := AlgebraicClosure (𝓞 (full N) ⧸ q)
    let red := ((algebraMap (𝓞 (full N) ⧸ q) k).comp (residueEmbedding N p q)).comp
      (Ideal.Quotient.mk p)
    ∃ x : k, IsPrimitiveRoot x d ∧
      (((U0 : Matrix (Fin 2) (Fin 2) (𝓞 (real N))).map red).charpoly = (X-1)^2) ∧
      (((U1 (realTraceInteger N m)).map red).charpoly = (X-1)^2) ∧
      (((Uinf (realTraceInteger N m)).map red).charpoly = (X-C x)*(X-C x⁻¹)) ∧
      (∀ v : Fin 2 → k, v ≠ 0 → ∀ a b : k,
        ((U0 : Matrix (Fin 2) (Fin 2) (𝓞 (real N))).map red) *ᵥ v = a • v →
        ((U1 (realTraceInteger N m)).map red) *ᵥ v = b • v → False) := by
  dsimp only
  let N := ell^f*d
  let k := AlgebraicClosure (𝓞 (full N) ⧸ q)
  let red : 𝓞 (full N) →+* k :=
    (algebraMap (𝓞 (full N) ⧸ q) k).comp (Ideal.Quotient.mk q)
  have hq : (ell : 𝓞 (full N)) ∈ q := by
    have h := (Ideal.mem_of_liesOver q p (ell : 𝓞 (real N))).mp hp
    simpa only [map_natCast] using h
  have hzero : (ell : k) = 0 := by
    have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hq
    have h : red (ell : 𝓞 (full N)) = 0 := by
      change algebraMap (𝓞 (full N) ⧸ q) k (Ideal.Quotient.mk q _) = 0
      rw [hz,map_zero]
    simpa only [map_natCast] using h
  letI : CharP k ell := (CharP.charP_iff_prime_eq_zero (R := k) (Fact.out : ell.Prime)).2 hzero
  let j := algebraMap (𝓞 (real N)) (𝓞 (full N))
  let r := red.comp j
  have he : ((algebraMap (𝓞 (full N) ⧸ q) k).comp (residueEmbedding N p q)).comp
      (Ideal.Quotient.mk p) = r := by
    rw [RingHom.comp_assoc,reduction_commutes]
    rfl
  rw [he]
  have ht : r (realTraceInteger N m) = red (integerTrace N m) := by
    change red (j (realTraceInteger N m)) = _
    rw [real_integer_trace_map]
  obtain ⟨a0,a1,a2⟩ := PriorityAdmissible.labelled_triple_comparison r _ _ ht
  obtain ⟨b0,b1,b2⟩ := coefficient_map red (integerTrace N m)
  rw [a0,a1,a2,← b0,← b1,← b2]
  exact trace_obstruction_at_reduction ell f d m hd hc hm red

end
end PaperIII.Manuscript79PrimeReduction
