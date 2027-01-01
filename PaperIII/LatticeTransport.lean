import PaperIII.RevisedProof62

namespace PaperIII.Revised62
open AdjacentLatticeQuotients
noncomputable section
variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

def mappedSeries (f : M →ₗ[S] M) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule S M)) : CompositionSeries (Submodule S M) :=
  ⟨s.length, fun i => (s i).map f, fun i => Submodule.map_covBy_of_injective hf (s.step i)⟩

def mappedFactor (f : M →ₗ[S] M) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule S M)) (i : Fin s.length) :
    compositionFactor s i ≃ₗ[S] compositionFactor (mappedSeries f hf s) i := by
  let U := s i.succ
  let L := s i.castSucc
  let e := Submodule.equivMapOfInjective f hf U
  change (U ⧸ L.comap U.subtype) ≃ₗ[S]
    (U.map f ⧸ (L.map f).comap (U.map f).subtype)
  apply Submodule.Quotient.equiv _ _ e
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨(y : M),hy,rfl⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp
      (show (x : M) ∈ L.map f from hx)
    let z := e.symm x
    have hz : f (z : M) = (x : M) := Submodule.map_equivMapOfInjective_symm_apply f hf U x
    have eq : y = (z : M) := hf (he.trans hz.symm)
    exact Submodule.mem_map.mpr ⟨z,show (z : M) ∈ L from eq ▸ hy,e.apply_symm_apply x⟩

theorem mappedMultiplicity (Q : Type*) [AddCommGroup Q] [Module S Q]
    (f : M →ₗ[S] M) (hf : Function.Injective f)
    (s : CompositionSeries (Submodule S M)) :
    factorMultiplicity Q (mappedSeries f hf s) = factorMultiplicity Q s := by
  classical
  unfold factorMultiplicity
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨i.1, ⟨(mappedFactor f hf s i.1).trans (Classical.choice i.2)⟩⟩
      invFun := fun j => ⟨j.1, ⟨(mappedFactor f hf s j.1).symm.trans (Classical.choice j.2)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

-- For a chain A ≤ L compare the two refinements of [πA,L].
-- small, large and gap are the series of A/πA, L/πL and L/A.
theorem lattice_multiplicity (Q : Type*) [AddCommGroup Q] [Module S Q]
    (f : M →ₗ[S] M) (hf : Function.Injective f)
    (small large gap : CompositionSeries (Submodule S M))
    (ha : small.head = gap.head.map f) (hb : small.last = gap.head)
    (hc : large.head = gap.last.map f) (hd : large.last = gap.last) :
    factorMultiplicity Q small = factorMultiplicity Q large := by
  let t := mappedSeries f hf gap
  have ht : t.last = large.head := hc.symm
  have he := factorMultiplicity_eq Q (small.smash gap hb) (t.smash large ht)
    (by rw [RelSeries.head_smash, RelSeries.head_smash]; exact ha)
    (by rw [RelSeries.last_smash, RelSeries.last_smash]; exact hd.symm)
  rw [factorMultiplicity_smash, factorMultiplicity_smash] at he
  have hmt : factorMultiplicity Q t = factorMultiplicity Q gap :=
    mappedMultiplicity Q f hf gap
  rw [hmt, Nat.add_comm (factorMultiplicity Q gap)] at he
  exact Nat.add_right_cancel he

end
end PaperIII.Revised62
