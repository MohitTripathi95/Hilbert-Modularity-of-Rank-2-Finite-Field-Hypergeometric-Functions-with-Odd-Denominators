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

/- Relative abelianity is proved over a variable base field, avoiding
competing rational-algebra instances on intermediate-field types.
The actual real cyclotomic specialization is retained separately in
FinalFields.actual_real_edge. -/
theorem finite_abelian_real_edge {A F : Type*} [Field A] [Field F] [Algebra A F]
    [FiniteDimensional A F] [IsAbelianGalois A F]
    (S T : IntermediateField A F) (h : S ≤ T) :
    letI : Algebra S T := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsAbelianGalois S T :=
  NearTermFields.relative_abelian S T h

theorem cyclic_factors {A B : Type} [Field A] [Field B] [Algebra A B]
    [FiniteDimensional A B] [IsAbelianGalois A B] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty ((B ≃ₐ[A] B) ≃* ((i : ι) → Multiplicative (ZMod (n i)))) := by
  exact CommGroup.equiv_prod_multiplicative_zmod_of_finite (B ≃ₐ[A] B)

end
end PaperIII.Manuscript35
