import PaperIII.AlgebraicTwistPromotion

-- Unconditional modularity | 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7
-- Start 4.3 alongside 4.2. Check the upper and lower quarter cases separately. Combine 4.2 and 4.6 only after both close.


namespace PaperIII.RevisedModularity

-- MPVT, arXiv:2612.18507v1, Theorem A, specialization exclusions.
-- This is only the arithmetic part of the reflection reduction:
-- the motivic reflection/twist and CM inputs require their own proofs.
def mpvtExcluded (t : ℚ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 1/2 ∨ t = 4 ∨
  t = 1/4 ∨ t = 4/3 ∨ t = 3/4

theorem mpvt_reflection_obstruction (t : ℚ) :
    (mpvtExcluded t ∧ mpvtExcluded (1-t)) ↔
      t = 0 ∨ t = 1 ∨ t = 1/2 ∨ t = 1/4 ∨ t = 3/4 := by
  constructor
  · rintro ⟨ht, hr⟩
    unfold mpvtExcluded at ht hr
    rcases ht with h | h | h | h | h | h | h | h
    all_goals subst t <;> norm_num at hr ⊢
  · intro h
    rcases h with h | h | h | h | h
    all_goals subst t <;> norm_num [mpvtExcluded]

end PaperIII.RevisedModularity
