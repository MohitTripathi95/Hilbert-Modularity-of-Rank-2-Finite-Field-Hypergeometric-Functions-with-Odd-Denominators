import PaperIII.AbsoluteRankTwoSchur
/-! Close the cyclic Schur normalization of manuscript Lemma 46.
The only irreducibility hypothesis in the final statement is absolute
irreducibility after extension to an actual algebraic closure. -/
namespace PaperIII.FiniteFieldDescentAssembly
open Matrix Function AbsoluteRankTwoSchur FrobeniusIntertwinerDescent
noncomputable section
variable {K L G : Type*} [Field K] [Field L] [Algebra K L] [Group G]
  [Fintype K] [Fintype L] [FiniteDimensional K L] [IsGalois K L]

theorem schur_power_in_base (r : G →* Matrix (Fin 2) (Fin 2) L)
    (ha : AbsolutelyIrreducible r) (T : (V L) →+ V L)
    (hT : ∀ c v, T (c • v) = FiniteField.frobeniusAlgEquivOfAlgebraic K L c • T v)
    (hcomm : ∀ g v, T (FinalOddness.matrixRep r g v) = FinalOddness.matrixRep r g (T v))
    (hb : Function.Bijective T) :
    ∃ a : Kˣ, ∀ v, (T^[Module.finrank K L]) v = algebraMap K L (a:K) • v := by
  let d := Module.finrank K L
  let sigma := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hp : sigma^d = 1 := by
    change sigma ^ Module.finrank K L = 1
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L]
    exact pow_orderOf_eq_one sigma
  let P : Module.End L (V L) :=
    { toFun := CyclicActionDescent.iterAdd T d
      map_add' := map_add _
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply,CyclicActionDescent.iterAdd_apply]
        rw [CyclicSemilinear.semilinear_iterate sigma T hT,hp]
        rfl }
  have hP (v : V L) : P v = (T^[d]) v := CyclicActionDescent.iterAdd_apply T d v
  have hiter (g : G) (n : ℕ) (v : V L) :
      (T^[n]) (FinalOddness.matrixRep r g v) = FinalOddness.matrixRep r g ((T^[n]) v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hcomm]
  obtain ⟨a,ha'⟩ := scalar_commutant r ha P (fun g v => by rw [hP,hP,hiter])
  have hs (v : V L) : (T^[d]) v = a • v := by
    rw [← hP,ha']
    rfl
  have ha0 : a ≠ 0 := by
    intro hz
    let v : V L := fun _ => 1
    have hv : v ≠ 0 := by intro h; exact one_ne_zero (congrFun h 0)
    have hzero : (T^[d]) (0 : V L) = 0 := by rw [hs,smul_zero]
    have he : (T^[d]) v = (T^[d]) 0 := by rw [hs,hz,zero_smul,hzero]
    exact hv (hb.1.iterate d he)
  have hfix : sigma a = a := by
    let w : V L := fun _ => 1
    obtain ⟨v,hv⟩ := hb.2 w
    have he : T ((T^[d]) v) = (T^[d]) (T v) := by
      exact (Function.Commute.self_iterate (⇑T) d) v
    rw [hs,hT,hs,hv] at he
    have hh := congrFun he 0
    change sigma a * 1 = a * 1 at hh
    simpa only [mul_one] using hh
  have hall (s : L ≃ₐ[K] L) : s a = a := by
    obtain ⟨n,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).surjective s
    change (sigma^n.val) a = a
    have hh (j : ℕ) : (sigma^j) a = a := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ']
        change sigma ((sigma^j) a) = a
        rw [ih,hfix]
    exact hh n.val
  obtain ⟨b,hb'⟩ := FiniteTraceDescent.fixed_entry_descends (k := K) a hall
  have hb0 : b ≠ 0 := by
    intro hz
    apply ha0
    rw [← hb',hz,map_zero]
  refine ⟨Units.mk0 b hb0,?_⟩
  intro v
  change (T^[d]) v = algebraMap K L b • v
  rw [hb',hs]

theorem finite_trace_field_descent (r : G →* Matrix (Fin 2) (Fin 2) L)
    (h2 : (2:K) ≠ 0) (ha : AbsolutelyIrreducible r)
    (ht : ∀ g, ∃ t : K, algebraMap K L t = (r g).trace) :
    ∃ (B : Module.Basis (Fin 2) L (V L)) (s : G →* Matrix (Fin 2) (Fin 2) K),
      ∀ g, (s g).map (algebraMap K L) = LinearMap.toMatrix B B (FinalOddness.matrixRep r g) := by
  let sigma := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  letI : Representation.IsIrreducible (FinalOddness.matrixRep r) := base_irreducible r ha
  letI : Representation.IsIrreducible (FinalOddness.matrixRep (frobeniusTwist sigma r)) :=
    no_eigenline_irreducible _ (frobenius_no_eigenline sigma r (irreducible_no_eigenline r))
  obtain ⟨e⟩ := trace_field_intertwiner sigma r h2 ht
  let T := semilinearIntertwiner sigma r e
  obtain ⟨hT,hc⟩ := semilinear_intertwiner_properties sigma r e
  have hbij : Function.Bijective T := by
    have hf : Function.Bijective (coordinateFrobenius sigma : V L →+ V L) := by
      constructor
      · intro v w h
        ext i
        exact sigma.injective (congrFun h i)
      · intro v
        exact ⟨fun i => sigma.symm (v i),by ext i; exact sigma.apply_symm_apply _⟩
    exact e.toLinearEquiv.bijective.comp hf
  obtain ⟨a,ha'⟩ := schur_power_in_base (K := K) r ha T hT hc hbij
  exact normalized_model (FinalOddness.matrixRep r) T hT hc a ha'

end
end PaperIII.FiniteFieldDescentAssembly
