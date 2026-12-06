import PaperIII.PriorityAdmissible
import PaperIII.ManuscriptFields
/-! Algebraic admissibility and labelled coefficient comparison.
Geometric rigidity and the GPRV local monodromy theorem remain open. -/
namespace PaperIII.TrackAMonodromy
open Matrix LemmaMonodromy
noncomputable section
variable {K L : Type*} [Field K] [Field L]

theorem primitive_triple_no_eigenline {N m : ℕ} (hN : 3 ≤ N)
    {z : K} (hz : IsPrimitiveRoot z N) (hm : m.Coprime N)
    (v : Fin 2 → K) (hv : v ≠ 0) (a b : K)
    (ha : U0 *ᵥ v = a • v) (hb : U1 (z^m + z⁻¹^m) *ᵥ v = b • v) : False :=
  no_common_eigenvector _ (PriorityAdmissible.tau_ne_two hN hz hm) v hv a b ha hb

theorem primitive_triple_after_embedding (f : K →+* L) {N m : ℕ}
    (hN : 3 ≤ N) {z : K} (hz : IsPrimitiveRoot z N) (hm : m.Coprime N)
    (v : Fin 2 → L) (hv : v ≠ 0) (a b : L)
    (ha : ((U0 : Matrix (Fin 2) (Fin 2) K).map f) *ᵥ v = a • v)
    (hb : ((U1 (z^m + z⁻¹^m)).map f) *ᵥ v = b • v) : False := by
  obtain ⟨h0,h1,_⟩ := coefficient_map f (z^m + z⁻¹^m)
  rw [h0] at ha
  rw [h1] at hb
  have ht : f (z^m + z⁻¹^m) ≠ 2 := by
    intro h
    apply PriorityAdmissible.tau_ne_two hN hz hm
    apply f.injective
    calc
      f (z^m + z⁻¹^m) = (2 : L) := h
      _ = f (2 : K) := (map_ofNat f 2).symm
  exact no_common_eigenvector _ ht v hv a b ha hb

theorem labelled_trace_product (f : K →+* L) (t : K) :
    (((U0 : Matrix (Fin 2) (Fin 2) K).map f) * (U1 t).map f).trace = f t := by
  obtain ⟨h0,h1,_⟩ := coefficient_map f t
  rw [h0,h1,trace_product]

end
end PaperIII.TrackAMonodromy
