import PaperIII.LemmaMonodromy

/-! Source lemma 67, lem:unipotent-frobenius, lines 3316–3330.
The rational nilpotent basis construction is adapted from the supplied
AxiomProver LinearAlgebra/UnipotentBasis.lean. The theorem below treats
arbitrary coefficient extensions via the matrices in that rational
basis, rather than assuming a chosen invariant line is rational. -/
namespace PaperIII.PriorityUnipotent
open Matrix Polynomial
noncomputable section
variable {k : Type*} [Field k]

theorem nilpotent_basis (N : Module.End k (Fin 2 → k))
    (hN : N^2 = 0) (v : Fin 2 → k) (hv : N v ≠ 0) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k), b 0 = N v ∧ b 1 = v := by
  classical
  have hNv : N (N v) = 0 := by
    have h := congrArg (fun f : Module.End k (Fin 2 → k) => f v) hN
    simpa only [pow_two, Module.End.mul_apply, LinearMap.zero_apply] using h
  have hi : LinearIndependent k ![N v,v] := by
    apply linearIndependent_fin2.mpr
    refine ⟨?_,?_⟩
    · simpa only [Matrix.cons_val_one,Matrix.cons_val_fin_one] using
        (show v ≠ 0 from fun h => hv (by simp [h]))
    · intro a ha
      change a • v = N v at ha
      have h := congrArg N ha
      rw [map_smul,hNv] at h
      have ha0 : a = 0 := (smul_eq_zero.mp h).resolve_right hv
      exact hv (by simpa [ha0] using ha.symm)
  refine ⟨basisOfPiSpaceOfLinearIndependent hi,?_,?_⟩ <;>
    simp only [coe_basisOfPiSpaceOfLinearIndependent,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]

theorem rational_unipotent_normal_basis
    (U : Module.End k (Fin 2 → k)) (hne : U ≠ 1) (hu : (U-1)^2 = 0) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k),
      LinearMap.toMatrix b b U = LemmaMonodromy.U0 := by
  classical
  let N := U-1
  have hn : N ≠ 0 := sub_ne_zero.mpr hne
  have hv : ∃ v, N v ≠ 0 := by
    by_contra! h
    apply hn
    apply LinearMap.ext
    intro v
    exact h v
  obtain ⟨v,hv⟩ := hv
  obtain ⟨b,hb0,hb1⟩ := nilpotent_basis N hu v hv
  have hNv : N (N v) = 0 := by
    have h := congrArg (fun f : Module.End k (Fin 2 → k) => f v) hu
    simpa only [← show N = U-1 from rfl,pow_two,Module.End.mul_apply,LinearMap.zero_apply] using h
  have h0 : U (b 0) = b 0 := by
    rw [hb0]
    change (U-1) (N v) = 0 at hNv
    simpa [sub_eq_zero] using hNv
  have h1 : U (b 1) = b 0+b 1 := by
    rw [hb0,hb1]
    change U v = (U-1) v+v
    simp
  refine ⟨b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply,h0,h1,LemmaMonodromy.U0]

theorem irreducible_charpoly_lower_left (A : Matrix (Fin 2) (Fin 2) k)
    (hi : Irreducible A.charpoly) : A 1 0 ≠ 0 := by
  intro hz
  have hr : A.charpoly.IsRoot (A 0 0) := by
    change A.charpoly.eval (A 0 0) = 0
    rw [Matrix.charpoly_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two,hz]
    simp
    ring
  have hd := Polynomial.degree_eq_one_of_irreducible_of_root hi hr
  have hd' : A.charpoly.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  have hd2 : A.charpoly.natDegree = 2 := by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  exact (by decide : (2 : ℕ) ≠ 1) (hd2.symm.trans hd')

theorem no_common_line_normal_basis {E : Type*} [Field E] (f : k →+* E)
    (A : Matrix (Fin 2) (Fin 2) k) (hi : Irreducible A.charpoly)
    (v : Fin 2 → E) (hv : v ≠ 0) (a b : E)
    (hU : (LemmaMonodromy.U0 : Matrix (Fin 2) (Fin 2) E) *ᵥ v = a • v)
    (hA : (A.map f) *ᵥ v = b • v) : False := by
  have h0 := congrFun hU 0
  have h1 := congrFun hU 1
  have hA1 := congrFun hA 1
  simp [LemmaMonodromy.U0,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
  have hv1 : v 1 = 0 := by
    by_contra hn
    have hz : (a-1)*v 1 = 0 := by linear_combination -h1
    have ha : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
    subst a
    exact hn (by linear_combination h0)
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i <;> simp [h,hv1]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv1] at hA1
  exact (irreducible_charpoly_lower_left A hi) (hA1.resolve_right hv0)

/-- In a rational basis the two operators have no common invariant line
over any extension field. Applied to elements of H this excludes every
proper nonzero invariant subspace of its two-dimensional scalar extension. -/
theorem unipotent_frobenius_arbitrary_extension
    (U A : Module.End k (Fin 2 → k)) (hne : U ≠ 1) (hu : (U-1)^2 = 0)
    (hi : Irreducible A.charpoly) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k),
      ∀ (E : Type*) [Field E] (f : k →+* E) (v : Fin 2 → E) (hv : v ≠ 0)
        (a c : E),
        ((LinearMap.toMatrix b b U).map f) *ᵥ v = a • v →
        ((LinearMap.toMatrix b b A).map f) *ᵥ v = c • v → False := by
  obtain ⟨b,hb⟩ := rational_unipotent_normal_basis U hne hu
  refine ⟨b,?_⟩
  intro E _ f v hv a c hU hA
  have hAi : Irreducible (LinearMap.toMatrix b b A).charpoly := by
    simpa only [LinearMap.charpoly_toMatrix] using hi
  rw [hb,(LemmaMonodromy.coefficient_map f (0:k)).1] at hU
  exact no_common_line_normal_basis f _ hAi v hv a c hU hA

end
end PaperIII.PriorityUnipotent
