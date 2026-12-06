import PaperIII.ManuscriptFields
/-! Lemma 35: apply the actual cyclotomic abelian Galois extension to
the two trace fields. A product of finite cyclic groups is obtained
from Mathlib. Translating the cyclic-factor filtration into an
explicit intermediate-field tower remains a correspondence gate. -/
namespace PaperIII.Manuscript35
open IntermediateField
open scoped IsMulCommutative
noncomputable section

theorem real_subfields_inclusion {F : Type*} [Field F] [Algebra ℚ F]
    {M N : ℕ} [NeZero N] {z w : F}
    (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w M) (hd : M ∣ N) :
    NearTermFields.realField w ≤ NearTermFields.realField z :=
  NearTermFields.real_field_of_divisor hz hw hd

set_option maxHeartbeats 1000000 in
theorem finite_abelian_real_edge {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] [IsAbelianGalois ℚ F]
    {M N : ℕ} [NeZero N] {z w : F}
    (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w M) (hd : M ∣ N) :
    let A := NearTermFields.realField w
    let B := NearTermFields.realField z
    letI : Algebra A B := (IntermediateField.inclusion (real_subfields_inclusion hz hw hd)).toRingHom.toAlgebra
    IsAbelianGalois A B := by
  let A : IntermediateField ℚ F := NearTermFields.realField w
  let B : IntermediateField ℚ F := NearTermFields.realField z
  have h : A ≤ B := real_subfields_inclusion hz hw hd
  exact NearTermFields.relative_abelian A B h

theorem cyclic_factors {A B : Type} [Field A] [Field B] [Algebra A B]
    [FiniteDimensional A B] [IsAbelianGalois A B] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty ((B ≃ₐ[A] B) ≃* ((i : ι) → Multiplicative (ZMod (n i)))) := by
  exact CommGroup.equiv_prod_multiplicative_zmod_of_finite (B ≃ₐ[A] B)

end
end PaperIII.Manuscript35
