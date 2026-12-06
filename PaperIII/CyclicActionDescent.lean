import PaperIII.CyclicSemilinear
import PaperIII.FinalOddness
/-! Construct the actual cyclic action from a normalized semilinear map,
then produce a base-field matrix representation in a fixed basis.
The initial Frobenius intertwiner and its scalar Schur power are separate
remaining obligations of the original lemma. -/
namespace PaperIII.CyclicActionDescent
open Function
noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [AddCommGroup V] [Module L V]

def iterAdd (T : V →+ V) : ℕ → V →+ V
  | 0 => AddMonoidHom.id V
  | n+1 => T.comp (iterAdd T n)

theorem iterAdd_apply (T : V →+ V) (n : ℕ) (v : V) :
    iterAdd T n v = (T^[n]) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change T (iterAdd T n v) = _
    rw [ih]

theorem iterate_mod_period (T : V →+ V) (d n : ℕ)
    (hT : ∀ v, (T^[d]) v = v) (v : V) :
    (T^[n]) v = (T^[n % d]) v := by
  have hd : (T^[d]) = id := funext hT
  have he : n = n % d + d * (n/d) := (Nat.mod_add_div n d).symm
  conv_lhs => rw [he]
  rw [Function.iterate_add_apply, Function.iterate_mul, hd, Function.iterate_id]
  rfl

theorem power_mod_period (sigma : L ≃ₐ[K] L) (d n : ℕ)
    (hs : sigma^d = 1) : sigma^n = sigma^(n % d) := by
  have he : n = n % d + d * (n/d) := (Nat.mod_add_div n d).symm
  conv_lhs => rw [he]
  rw [pow_add,pow_mul,hs,one_pow,mul_one]

def actionOfCyclic (sigma : L ≃ₐ[K] L) (d : ℕ) (hd : 0 < d)
    (hs : sigma^d = 1)
    (hgen : Function.Bijective (fun i : Fin d => sigma^i.val))
    (T : V →+ V) (hT : ∀ c v, T (c • v) = sigma c • T v)
    (hperiod : ∀ v, (T^[d]) v = v) :
    SemilinearFixedBasis.Action (K := K) (L := L) (V := V) := by
  classical
  let e := Equiv.ofBijective (fun i : Fin d => sigma^i.val) hgen
  let A : (L ≃ₐ[K] L) → V →+ V := fun g => iterAdd T (e.symm g).val
  have hp (n : ℕ) (v : V) : A (sigma^n) v = (T^[n]) v := by
    have hidx : e.symm (sigma^n) = ⟨n%d,Nat.mod_lt _ hd⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact power_mod_period sigma d n hs
    change iterAdd T (e.symm (sigma^n)).val v = _
    rw [hidx,iterAdd_apply]
    exact (iterate_mod_period T d n hperiod v).symm
  refine ⟨A,?_,?_,?_⟩
  · intro v
    simpa using hp 0 v
  · intro g h v
    obtain ⟨i,rfl⟩ := hgen.surjective g
    obtain ⟨j,rfl⟩ := hgen.surjective h
    change A (sigma^i.val * sigma^j.val) v = A (sigma^i.val) (A (sigma^j.val) v)
    rw [← pow_add,hp,hp,hp,Function.iterate_add_apply]
  · intro g c v
    obtain ⟨i,rfl⟩ := hgen.surjective g
    change A (sigma^i.val) (c • v) = (sigma^i.val) c • A (sigma^i.val) v
    rw [hp,hp,CyclicSemilinear.semilinear_iterate sigma T hT]

theorem fixed_basis_model {G : Type*} [Group G] [Finite L]
    (A : SemilinearFixedBasis.Action (K := K) (L := L) (V := Fin 2 → L))
    (r : Representation L G (Fin 2 → L))
    (hcomm : ∀ g s v, A.act s (r g v) = r g (A.act s v)) :
    ∃ (b : Module.Basis (Fin 2) L (Fin 2 → L))
      (s : G →* Matrix (Fin 2) (Fin 2) K),
      ∀ g, (s g).map (algebraMap K L) = LinearMap.toMatrix b b (r g) := by
  classical
  obtain ⟨ι,b,hb⟩ := SemilinearFixedBasis.exists_fixed_basis A
  letI : Finite ι := Finite.of_injective b b.injective
  letI : Fintype ι := Fintype.ofFinite ι
  have hc : Fintype.card ι = 2 := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let e : ι ≃ Fin 2 := (Fintype.equivFin ι).trans (finCongr hc)
  let B := b.reindex e
  have hB (i : Fin 2) (s : L ≃ₐ[K] L) : A.act s (B i) = B i := by
    simpa [B] using hb (e.symm i) s
  let R : G →* Matrix (Fin 2) (Fin 2) L :=
    { toFun := fun g => LinearMap.toMatrix B B (r g)
      map_one' := by simp
      map_mul' := by intro g h; rw [map_mul,LinearMap.toMatrix_mul] }
  have hf (g : G) (j : Fin 2) : r g (B j) ∈ SemilinearFixedBasis.fixed A := by
    intro s
    rw [hcomm,hB]
  have hentry (g : G) (i j : Fin 2) :
      ∃ c : K, algebraMap K L c = R g i j := by
    simpa [R,LinearMap.toMatrix_apply] using
      SemilinearFixedBasis.fixed_basis_coordinates A B hB (r g (B j)) (hf g j) i
  obtain ⟨s,hs⟩ := FiniteTraceDescent.representation_from_fixed_entries R hentry
  exact ⟨B,s,hs⟩

end
end PaperIII.CyclicActionDescent
