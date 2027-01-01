import PaperIII.CyclicActionDescent
import PaperIII.ComparisonIntegration
import PaperIII.NearTermSchur
/-! The Frobenius-conjugate representation is constructed explicitly.
The trace-field comparison produces an intertwiner over the original
finite field when both representations are irreducible. The normalized
semilinear operator then yields the actual descended matrix model.
Absolute irreducibility must still be connected to both irreducibilities
and the scalar Schur-power condition for the original manuscript lemma. -/
namespace PaperIII.FrobeniusIntertwinerDescent
open Matrix Function
noncomputable section
variable {K L G : Type*} [Field K] [Field L] [Algebra K L] [Group G]

def frobeniusTwist (sigma : L ≃ₐ[K] L)
    (r : G →* Matrix (Fin 2) (Fin 2) L) : G →* Matrix (Fin 2) (Fin 2) L :=
  Manuscript38.reductionRepresentation sigma.toRingHom r

theorem trace_field_intertwiner (sigma : L ≃ₐ[K] L)
    (r : G →* Matrix (Fin 2) (Fin 2) L) (h2 : (2:K) ≠ 0)
    (ht : ∀ g, ∃ t : K, algebraMap K L t = (r g).trace)
    [Representation.IsIrreducible (FinalOddness.matrixRep r)]
    [Representation.IsIrreducible (FinalOddness.matrixRep (frobeniusTwist sigma r))] :
    Nonempty (Representation.Equiv
      (FinalOddness.matrixRep (frobeniusTwist sigma r)) (FinalOddness.matrixRep r)) := by
  apply SharedBrauerNesbitt.irreducible_trace_iso
  · have hh : (2:L) ≠ 0 := by
      intro h
      apply h2
      apply (algebraMap K L).injective
      simpa only [map_ofNat,map_zero] using h
    simpa using hh
  · intro g
    rw [ComparisonIntegration.matrix_character,ComparisonIntegration.matrix_character]
    change ((r g).map sigma.toRingHom).trace = (r g).trace
    have h := (FiniteTraceDescent.galois_fixed_trace_det r h2 ht sigma g).1
    rw [Matrix.trace_fin_two,Matrix.map_apply,Matrix.map_apply]
    change sigma (r g 0 0) + sigma (r g 1 1) = (r g).trace
    rw [← map_add sigma, ← Matrix.trace_fin_two]
    exact h

def coordinateFrobenius (sigma : L ≃ₐ[K] L) : (Fin 2 → L) →+ (Fin 2 → L) where
  toFun v i := sigma (v i)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

theorem coordinate_frobenius_commutes (sigma : L ≃ₐ[K] L)
    (r : G →* Matrix (Fin 2) (Fin 2) L) (g : G) (v : Fin 2 → L) :
    coordinateFrobenius sigma (FinalOddness.matrixRep r g v) =
      FinalOddness.matrixRep (frobeniusTwist sigma r) g (coordinateFrobenius sigma v) := by
  ext i
  change sigma ((r g).mulVec v i) = ((r g).map sigma.toRingHom).mulVec (fun j => sigma (v j)) i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,map_add,map_mul]

def semilinearIntertwiner (sigma : L ≃ₐ[K] L)
    (r : G →* Matrix (Fin 2) (Fin 2) L)
    (e : Representation.Equiv (FinalOddness.matrixRep (frobeniusTwist sigma r))
      (FinalOddness.matrixRep r)) : (Fin 2 → L) →+ (Fin 2 → L) :=
  e.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (coordinateFrobenius sigma)

theorem semilinear_intertwiner_properties (sigma : L ≃ₐ[K] L)
    (r : G →* Matrix (Fin 2) (Fin 2) L)
    (e : Representation.Equiv (FinalOddness.matrixRep (frobeniusTwist sigma r))
      (FinalOddness.matrixRep r)) :
    (∀ c v, semilinearIntertwiner sigma r e (c • v) =
      sigma c • semilinearIntertwiner sigma r e v) ∧
    (∀ g v, semilinearIntertwiner sigma r e (FinalOddness.matrixRep r g v) =
      FinalOddness.matrixRep r g (semilinearIntertwiner sigma r e v)) := by
  constructor
  · intro c v
    have h : coordinateFrobenius sigma (c • v) = sigma c • coordinateFrobenius sigma v := by
      ext i
      change sigma (c * v i) = sigma c * sigma (v i)
      exact map_mul sigma c (v i)
    change e.toLinearEquiv (coordinateFrobenius sigma (c • v)) =
      sigma c • e.toLinearEquiv (coordinateFrobenius sigma v)
    rw [h,map_smul]
  · intro g v
    change e.toLinearEquiv (coordinateFrobenius sigma (FinalOddness.matrixRep r g v)) = _
    rw [coordinate_frobenius_commutes]
    exact Representation.IntertwiningMap.isIntertwining
      (FinalOddness.matrixRep (frobeniusTwist sigma r)) (FinalOddness.matrixRep r)
      e.toIntertwiningMap g (coordinateFrobenius sigma v)

theorem normalized_model [Fintype K] [Fintype L] [FiniteDimensional K L] [IsGalois K L]
    (r : Representation L G (Fin 2 → L)) (T : (Fin 2 → L) →+ (Fin 2 → L))
    (hT : ∀ c v, T (c • v) = FiniteField.frobeniusAlgEquivOfAlgebraic K L c • T v)
    (hc : ∀ g v, T (r g v) = r g (T v))
    (a : Kˣ)
    (ha : ∀ v, (T^[Module.finrank K L]) v = algebraMap K L (a:K) • v) :
    ∃ (B : Module.Basis (Fin 2) L (Fin 2 → L)) (s : G →* Matrix (Fin 2) (Fin 2) K),
      ∀ g, (s g).map (algebraMap K L) = LinearMap.toMatrix B B (r g) := by
  classical
  let sigma := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  obtain ⟨b,hb⟩ := CyclicSemilinear.finite_norm_normalization T hT a ha
  let U : (Fin 2 → L) →+ (Fin 2 → L) :=
    { toFun := fun v => (b:L) • T v
      map_zero' := by simp
      map_add' := by intro x y; simp [smul_add] }
  have hU : ∀ c v, U (c • v) = sigma c • U v := by
    intro c v
    change (b:L) • T (c • v) = sigma c • ((b:L) • T v)
    rw [hT,smul_comm]
  have hUc : ∀ g v, U (r g v) = r g (U v) := by
    intro g v
    change (b:L) • T (r g v) = r g ((b:L) • T v)
    rw [hc,map_smul]
  have hp : sigma ^ Module.finrank K L = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L]
    exact pow_orderOf_eq_one sigma
  have hgen := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  let A := CyclicActionDescent.actionOfCyclic sigma (Module.finrank K L)
    Module.finrank_pos hp hgen U hU hb
  apply CyclicActionDescent.fixed_basis_model A r
  intro g s v
  change CyclicActionDescent.iterAdd U _ (r g v) =
    r g (CyclicActionDescent.iterAdd U _ v)
  have hh (n : ℕ) : ∀ w, CyclicActionDescent.iterAdd U n (r g w) =
      r g (CyclicActionDescent.iterAdd U n w) := by
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      change U (CyclicActionDescent.iterAdd U n (r g w)) =
        r g (U (CyclicActionDescent.iterAdd U n w))
      rw [ih,hUc]
  exact hh _ v

end
end PaperIII.FrobeniusIntertwinerDescent
