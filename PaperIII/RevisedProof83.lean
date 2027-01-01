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


/-- A matrix preserving or swapping a spanning pair of eigenlines of a
trace-zero matrix commutes or anticommutes with that matrix. This
derives the algebraic normalization condition used in pair_bound;
it does not yet construct the eigenlines from the subgroup index. -/
theorem normalizes_of_spanning_eigenpair {K : Type*} [Field K]
    (A C : Matrix (Fin 2) (Fin 2) K) (v w : Fin 2 → K) (l : K)
    (hv : C.mulVec v = l • v) (hw : C.mulVec w = (-l) • w)
    (spans : ∀ z : Fin 2 → K, ∃ a b : K, z = a • v + b • w)
    (pair : (∃ a b : K, A.mulVec v = a • v ∧ A.mulVec w = b • w) ∨
      (∃ a b : K, A.mulVec v = a • w ∧ A.mulVec w = b • v)) :
    A * C = C * A ∨ A * C = -(C * A) := by
  rcases pair with ⟨a,b,ha,hb⟩ | ⟨a,b,ha,hb⟩
  · left
    have ev : (A * C).mulVec v = (C * A).mulVec v := by
      simp only [← Matrix.mulVec_mulVec, hv, ha, Matrix.mulVec_smul, smul_smul]
      rw [mul_comm l a]
    have ew : (A * C).mulVec w = (C * A).mulVec w := by
      simp only [← Matrix.mulVec_mulVec, hw, hb, Matrix.mulVec_smul, smul_smul]
      rw [mul_comm (-l) b]
    have allv (z : Fin 2 → K) : (A * C).mulVec z = (C * A).mulVec z := by
      obtain ⟨c,d,rfl⟩ := spans z
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ev, ew]
    exact Matrix.ext_of_mulVec_single (fun i => allv (Pi.single i 1))
  · right
    have ev : (A * C).mulVec v = (-(C * A)).mulVec v := by
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv, hw, ha,
        Matrix.mulVec_smul, smul_smul]
      simp [mul_comm, neg_mul, mul_neg, neg_smul]
    have ew : (A * C).mulVec w = (-(C * A)).mulVec w := by
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv, hw, hb,
        Matrix.mulVec_smul, smul_smul]
      simp [mul_comm, neg_mul, mul_neg, neg_smul]
    have allv (z : Fin 2 → K) : (A * C).mulVec z = (-(C * A)).mulVec z := by
      obtain ⟨c,d,rfl⟩ := spans z
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ev, ew]
    exact Matrix.ext_of_mulVec_single (fun i => allv (Pi.single i 1))

/-- Apply the existing finite-cardinality bound to a split spanning
eigenpair stabilized as an unordered pair. The nonsplit scalar-extension
descent and construction of the pair from subgroup data remain separate. -/
theorem pair_bound_of_spanning_eigenpair {H : Type*} [Fintype H]
    (r : H → Mat) (hr : Function.Injective r) (C : Mat)
    (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1))
    (v w : V) (l : ZMod 5)
    (hv : C.mulVec v = l • v) (hw : C.mulVec w = (-l) • w)
    (spans : ∀ z : V, ∃ a b : ZMod 5, z = a • v + b • w)
    (pair : ∀ h, (∃ a b : ZMod 5, (r h).mulVec v = a • v ∧ (r h).mulVec w = b • w) ∨
      (∃ a b : ZMod 5, (r h).mulVec v = a • w ∧ (r h).mulVec w = b • v)) :
    Fintype.card H ≤ 50 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := cyclic_vector C ns
  exact pair_bound r hr C u hu
    (fun h => normalizes_of_spanning_eigenpair (r h) C v w l hv hw spans (pair h))


/-- The normalizer bound also applies to a nonsplit eigenpair after an
injective scalar extension: normalization descends entry by entry.
This does not construct the stabilized pair from the subgroup index. -/
theorem pair_bound_of_extension_eigenpair {H K : Type*} [Fintype H] [Field K]
    (f : ZMod 5 →+* K) (r : H → Mat) (hr : Function.Injective r)
    (C : Mat) (ns : ¬ (C 1 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = C 1 1))
    (v w : Fin 2 → K) (l : K)
    (hv : (C.map f).mulVec v = l • v)
    (hw : (C.map f).mulVec w = (-l) • w)
    (spans : ∀ z : Fin 2 → K, ∃ a b : K, z = a • v + b • w)
    (pair : ∀ h, (∃ a b : K, ((r h).map f).mulVec v = a • v ∧
      ((r h).map f).mulVec w = b • w) ∨
      (∃ a b : K, ((r h).map f).mulVec v = a • w ∧
      ((r h).map f).mulVec w = b • v)) :
    Fintype.card H ≤ 50 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have inj : Function.Injective (fun A : Mat => A.map f) := by
    intro A B h
    ext i j
    apply f.injective
    exact congrArg (fun D : Matrix (Fin 2) (Fin 2) K => D i j) h
  have hm (A B : Mat) : (A * B).map f = A.map f * B.map f := by
    ext i j
    change f ((A * B) i j) = (A.map f * B.map f) i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hn (A : Mat) : (-A).map f = -(A.map f) := by
    ext i j
    change f (-A i j) = -f (A i j)
    exact map_neg f _
  obtain ⟨u,hu⟩ := cyclic_vector C ns
  apply pair_bound r hr C u hu
  intro h
  rcases normalizes_of_spanning_eigenpair ((r h).map f) (C.map f)
    v w l hv hw spans (pair h) with e | e
  · left
    apply inj
    change (r h * C).map f = (C * r h).map f
    calc
      (r h * C).map f = (r h).map f * C.map f := hm (r h) C
      _ = C.map f * (r h).map f := e
      _ = (C * r h).map f := (hm C (r h)).symm
  · right
    apply inj
    change (r h * C).map f = (-(C * r h)).map f
    calc
      (r h * C).map f = (r h).map f * C.map f := hm (r h) C
      _ = -(C.map f * (r h).map f) := e
      _ = -((C * r h).map f) := congrArg Neg.neg (hm C (r h)).symm
      _ = (-(C * r h)).map f := (hn (C * r h)).symm

end PaperIII.Revised83
