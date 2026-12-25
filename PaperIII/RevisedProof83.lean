import Mathlib

namespace PaperIII.Revised83
abbrev V := Fin 2 → ZMod 5
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 5)

-- Evaluation on one vector determines a matrix intertwining C with ±C
-- once the sign is specified, since v and Cv span the plane.
theorem pair_bound {H : Type*} [Fintype H] (r : H → Mat)
    (hr : Function.Injective r) (C : Mat) (v : V)
    (cyclic : ∀ w : V, ∃ a b : ZMod 5, w = a • v + b • C.mulVec v)
    (normalizes : ∀ h, r h * C = C * r h ∨ r h * C = -(C * r h)) :
    Fintype.card H ≤ 50 := by
  classical
  let key : H → Bool × V := fun h => (decide (r h * C = C * r h), (r h).mulVec v)
  have inj : Function.Injective key := by
    intro g h e
    have ev : (r g).mulVec v = (r h).mulVec v := congrArg Prod.snd e
    have es : decide (r g * C = C * r g) = decide (r h * C = C * r h) :=
      congrArg Prod.fst e
    have ec : (r g).mulVec (C.mulVec v) = (r h).mulVec (C.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      by_cases hg : r g * C = C * r g
      · have hh : r h * C = C * r h := by simpa [hg] using es.symm
        rw [hg,hh,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ev]
      · have hh : ¬ r h * C = C * r h := by simpa [hg] using es.symm
        rw [(normalizes g).resolve_left hg,(normalizes h).resolve_left hh,
          Matrix.neg_mulVec,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ev]
    apply hr
    have allv (w : V) : (r g).mulVec w = (r h).mulVec w := by
      obtain ⟨a,b,rfl⟩ := cyclic w
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul,ev,ec]
    exact Matrix.ext_of_mulVec_single (fun i => allv (Pi.single i 1))
  have bound := Fintype.card_le_of_injective key inj
  simpa [V,Fintype.card_fun,ZMod.card] using bound

theorem cyclic_vector (C : Mat)
    (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1)) :
    ∃ v : V, ∀ w : V, ∃ a b : ZMod 5, w = a • v + b • C.mulVec v := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases h : C 1 0 = 0
  · by_cases j : C 0 1 = 0
    · have ne : C 0 0 - C 1 1 ≠ 0 := sub_ne_zero.mpr (fun e => ns ⟨h,j,e⟩)
      refine ⟨![1,1], fun w => ?_⟩
      let b := (w 0 - w 1) / (C 0 0 - C 1 1)
      have eq : b * (C 0 0 - C 1 1) = w 0 - w 1 := div_mul_cancel₀ _ ne
      refine ⟨w 1 - b*C 1 1,b,?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h,j] <;>
        linear_combination -eq
    · refine ⟨![0,1], fun w => ⟨w 1 - (w 0 / C 0 1)*C 1 1, w 0 / C 0 1, ?_⟩⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ j]
  · refine ⟨![1,0], fun w => ⟨w 0 - (w 1 / C 1 0)*C 0 0, w 1 / C 1 0, ?_⟩⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ h]

end PaperIII.Revised83
