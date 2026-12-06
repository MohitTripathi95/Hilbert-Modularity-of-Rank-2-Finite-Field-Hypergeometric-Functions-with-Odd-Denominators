import PaperIII.FrobeniusIntertwinerDescent
/-! Absolute irreducibility is stated using the actual scalar extension
to the algebraic closure. Rank-two invariant lines descend irreducibility
to the base and transfer it to Frobenius twists. Scalar endomorphisms
are obtained by Schur over the algebraic closure and entrywise descent. -/
namespace PaperIII.AbsoluteRankTwoSchur
open Matrix
noncomputable section
variable {L G : Type*} [Field L] [Group G]
abbrev V (L : Type*) := Fin 2 → L

def NoEigenline (r : G →* Matrix (Fin 2) (Fin 2) L) : Prop :=
  ∀ v : V L, v ≠ 0 → (∀ g : G, ∃ c : L, r g *ᵥ v = c • v) → False

theorem irreducible_no_eigenline (r : G →* Matrix (Fin 2) (Fin 2) L)
    [Representation.IsIrreducible (FinalOddness.matrixRep r)] : NoEigenline r := by
  intro v hv he
  let P := Submodule.span L ({v} : Set (V L))
  let U : Subrepresentation (FinalOddness.matrixRep r) :=
    { toSubmodule := P
      apply_mem_toSubmodule := by
        intro g w hw
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨b,hb⟩ := he g
        rw [map_smul]
        change c • (r g *ᵥ v) ∈ P
        rw [hb]
        exact P.smul_mem _ (P.smul_mem _ (Submodule.mem_span_singleton_self v)) }
  have hd : Module.finrank L U.toSubmodule = 1 := finrank_span_singleton hv
  rcases eq_bot_or_eq_top U with hu | hu
  · rw [hu] at hd
    change Module.finrank L (⊥ : Submodule L (V L)) = 1 at hd
    simp at hd
  · rw [hu] at hd
    change Module.finrank L (⊤ : Submodule L (V L)) = 1 at hd
    simp at hd

theorem no_eigenline_irreducible (r : G →* Matrix (Fin 2) (Fin 2) L)
    (he : NoEigenline r) : Representation.IsIrreducible (FinalOddness.matrixRep r) := by
  refine { exists_pair_ne := ⟨⊥,⊤,?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have hh := congrArg (fun U : Subrepresentation (FinalOddness.matrixRep r) => U.toSubmodule) h
    exact bot_ne_top hh
  · intro U
    by_contra hn
    push_neg at hn
    obtain ⟨hd,_⟩ := RankTwoSemisimplification.proper_subrep_dims
      (FinalOddness.matrixRep r) (by simp) U hn.1 hn.2
    have hbot : U.toSubmodule ≠ ⊥ := fun h => hn.1 (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v,hv,hne⟩ := U.toSubmodule.ne_bot_iff.mp hbot
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hd hv hne
    apply he v hne
    intro g
    have hm := U.apply_mem_toSubmodule g hv
    rw [hspan] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c,hc.symm⟩

theorem map_mulVec {M : Type*} [Field M] (f : L →+* M)
    (A : Matrix (Fin 2) (Fin 2) L) (v : V L) :
    (fun i => f ((A *ᵥ v) i)) = A.map f *ᵥ (fun i => f (v i)) := by
  ext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem map_no_eigenline_descends {M : Type*} [Field M] (f : L →+* M)
    (r : G →* Matrix (Fin 2) (Fin 2) L)
    (he : NoEigenline (Manuscript38.reductionRepresentation f r)) :
    NoEigenline r := by
  intro v hv h
  apply he (fun i => f (v i))
  · intro hz
    apply hv
    ext i
    apply f.injective
    simpa using congrFun hz i
  · intro g
    obtain ⟨c,hc⟩ := h g
    refine ⟨f c,?_⟩
    change (r g).map f *ᵥ (fun i => f (v i)) = _
    rw [← map_mulVec, hc]
    ext i
    change f (c * v i) = f c * f (v i)
    exact map_mul f _ _

theorem frobenius_no_eigenline {K : Type*} [Field K] [Algebra K L]
    (sigma : L ≃ₐ[K] L) (r : G →* Matrix (Fin 2) (Fin 2) L)
    (he : NoEigenline r) : NoEigenline (FrobeniusIntertwinerDescent.frobeniusTwist sigma r) := by
  apply map_no_eigenline_descends sigma.symm.toRingHom
  have hh : Manuscript38.reductionRepresentation sigma.symm.toRingHom
      (FrobeniusIntertwinerDescent.frobeniusTwist sigma r) = r := by
    ext g i j
    change sigma.symm (sigma (r g i j)) = r g i j
    exact sigma.symm_apply_apply _
  rw [hh]
  exact he

def AbsolutelyIrreducible (r : G →* Matrix (Fin 2) (Fin 2) L) : Prop :=
  Representation.IsIrreducible (FinalOddness.matrixRep
    (Manuscript38.reductionRepresentation (algebraMap L (AlgebraicClosure L)) r))

theorem base_irreducible (r : G →* Matrix (Fin 2) (Fin 2) L)
    (ha : AbsolutelyIrreducible r) :
    Representation.IsIrreducible (FinalOddness.matrixRep r) := by
  letI : Representation.IsIrreducible (FinalOddness.matrixRep
    (Manuscript38.reductionRepresentation (algebraMap L (AlgebraicClosure L)) r)) := ha
  exact no_eigenline_irreducible r
    (map_no_eigenline_descends (algebraMap L (AlgebraicClosure L)) r
      (irreducible_no_eigenline (Manuscript38.reductionRepresentation (algebraMap L (AlgebraicClosure L)) r)))

theorem scalar_commutant (r : G →* Matrix (Fin 2) (Fin 2) L)
    (ha : AbsolutelyIrreducible r) (T : Module.End L (V L))
    (hT : ∀ g v, T (FinalOddness.matrixRep r g v) =
      FinalOddness.matrixRep r g (T v)) :
    ∃ a : L, T = a • (1 : Module.End L (V L)) := by
  let C := AlgebraicClosure L
  let f : L →+* C := algebraMap L C
  let s := Manuscript38.reductionRepresentation f r
  letI : Representation.IsIrreducible (FinalOddness.matrixRep s) := ha
  let M := LinearMap.toMatrix' T
  have hcomm (g : G) : M * r g = r g * M := by
    have he : T * FinalOddness.matrixRep r g = FinalOddness.matrixRep r g * T := by
      apply LinearMap.ext
      exact hT g
    change T * (r g).toLin' = (r g).toLin' * T at he
    have hh := congrArg LinearMap.toMatrix' he
    simpa only [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_toLin',M] using hh
  let U : Module.End C (V C) := (M.map f).toLin'
  have hu (g : G) : U * FinalOddness.matrixRep s g = FinalOddness.matrixRep s g * U := by
    change (M.map f).toLin' * ((r g).map f).toLin' =
      ((r g).map f).toLin' * (M.map f).toLin'
    change (M.map f).toLin' ∘ₗ ((r g).map f).toLin' =
      ((r g).map f).toLin' ∘ₗ (M.map f).toLin'
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul]
    rw [← Matrix.map_mul,← Matrix.map_mul,hcomm]
  let I : Representation.IntertwiningMap (FinalOddness.matrixRep s) (FinalOddness.matrixRep s) :=
    ⟨U,fun g => hu g⟩
  obtain ⟨c,hc⟩ := NearTermSchur.schur_scalar (FinalOddness.matrixRep s) I
  change U = c • (1 : Module.End C (V C)) at hc
  have hm : M.map f = c • (1 : Matrix (Fin 2) (Fin 2) C) := by
    have hh := congrArg LinearMap.toMatrix' hc
    simpa [U,LinearMap.toMatrix'_one] using hh
  have h00 : f (M 0 0) = c := by
    have hh := congrFun (congrFun hm 0) 0
    simpa [Matrix.one_apply] using hh
  refine ⟨M 0 0,?_⟩
  apply LinearMap.toMatrix'.injective
  rw [map_smul,LinearMap.toMatrix'_one]
  change M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) L)
  ext i j
  apply f.injective
  have hh := congrFun (congrFun hm i) j
  rw [← h00] at hh
  by_cases hij : i=j
  · subst j
    simpa [Matrix.one_apply] using hh
  · simpa [Matrix.one_apply,hij] using hh

end
end PaperIII.AbsoluteRankTwoSchur
