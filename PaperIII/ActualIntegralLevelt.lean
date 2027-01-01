import PaperIII.ParallelMonodromy
import PaperIII.ArchiveAdmissible
import Mathlib.NumberTheory.NumberField.Basic

/-! Track A: actual algebraic integers of the chosen cyclotomic field.
The residue homomorphism is a genuine field-valued reduction, and the
conclusion applies to its composite with an algebraic closure embedding. -/
namespace PaperIII.ActualIntegralLevelt
open NumberField ManuscriptFields Matrix Polynomial LemmaMonodromy
noncomputable section

def rootInteger (N : ℕ) [NeZero N] : 𝓞 (full N) :=
  ⟨root N,(root_primitive N).isIntegral (NeZero.pos N)⟩

theorem rootInteger_primitive (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (rootInteger N) N := by
  apply (root_primitive N).of_map_of_injective
    (f := algebraMap (𝓞 (full N)) (full N))
  exact NumberField.RingOfIntegers.coe_injective (K := full N)

def inverseRootInteger (N : ℕ) [NeZero N] : 𝓞 (full N) :=
  ⟨(root N)⁻¹,(root_primitive N).inv.isIntegral (NeZero.pos N)⟩

theorem integer_root_inverse (N : ℕ) [NeZero N] :
    rootInteger N * inverseRootInteger N = 1 := by
  apply NumberField.RingOfIntegers.coe_injective (K := full N)
  change root N * (root N)⁻¹ = 1
  exact mul_inv_cancel₀ ((root_primitive N).ne_zero (NeZero.ne N))

def integerTrace (N m : ℕ) [NeZero N] : 𝓞 (full N) :=
  rootInteger N^m + inverseRootInteger N^m

theorem integerTrace_value (N m : ℕ) [NeZero N] :
    (integerTrace N m : full N) = root N^m + (root N)⁻¹^m := rfl

theorem trace_obstruction_at_reduction (ell f d m : ℕ) [Fact ell.Prime]
    (hd : 1 < d) (hc : ell.Coprime d) [NeZero (ell^f*d)]
    (hm : m.Coprime (ell^f*d))
    {k : Type*} [Field k] [CharP k ell]
    (red : 𝓞 (full (ell^f*d)) →+* k) :
    ∃ x : k, IsPrimitiveRoot x d ∧
      (((U0 : Matrix (Fin 2) (Fin 2) (𝓞 (full (ell^f*d)))).map red).charpoly = (X-1)^2) ∧
      (((U1 (integerTrace (ell^f*d) m)).map red).charpoly = (X-1)^2) ∧
      (((Uinf (integerTrace (ell^f*d) m)).map red).charpoly = (X-C x)*(X-C x⁻¹)) ∧
      (∀ v : Fin 2 → k, v ≠ 0 → ∀ a b : k,
        ((U0 : Matrix (Fin 2) (Fin 2) (𝓞 (full (ell^f*d)))).map red) *ᵥ v = a • v →
        ((U1 (integerTrace (ell^f*d) m)).map red) *ᵥ v = b • v → False) := by
  letI : NeZero d := ⟨by omega⟩
  letI : NeZero (d:k) := ⟨by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff k ell d).mp h
    have hg := Nat.dvd_gcd (dvd_refl ell) hdiv
    rw [show ell.gcd d = 1 from hc] at hg
    exact (Fact.out : ell.Prime).not_dvd_one hg⟩
  let z := rootInteger (ell^f*d)^m
  let w := inverseRootInteger (ell^f*d)^m
  have hz : IsPrimitiveRoot z (ell^f*d) := (rootInteger_primitive _).pow_of_coprime m hm
  have hw : z*w = 1 := by
    dsimp [z,w]
    rw [← mul_pow,integer_root_inverse,one_pow]
  have hx := ParallelMonodromy.primitive_root_block_reduction ell f d red hz
  have hx0 := hx.ne_zero (by omega)
  have hmul : red z * red w = 1 := by rw [← map_mul,hw,map_one]
  have hi : red w = (red z)⁻¹ := by
    apply mul_left_cancel₀ hx0
    rw [hmul,mul_inv_cancel₀ hx0]
  have ht : red (integerTrace (ell^f*d) m) = red z + (red z)⁻¹ := by
    change red (z+w) = _
    rw [map_add,hi]
  obtain ⟨h0,h1,h2⟩ := PriorityAdmissible.labelled_triple_comparison red _ _ ht
  rw [h0,h1,h2]
  exact ⟨red z,hx,ParallelMonodromy.levelt_residual_trace_obstruction hd (red z) hx⟩

end
end PaperIII.ActualIntegralLevelt
