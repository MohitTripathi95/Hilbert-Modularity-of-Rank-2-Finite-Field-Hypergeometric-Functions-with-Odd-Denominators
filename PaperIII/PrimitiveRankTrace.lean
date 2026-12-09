import PaperIII.ArchivePrimitiveProjectors
import Mathlib.LinearAlgebra.Trace

/-! The linear-algebra step of the primitive rank computation.
The actual geometric trace and finite-dimensionality inputs must still
be proved for the smooth proper Euler model. -/
namespace PaperIII.PrimitiveRankTrace
open LinearMap
noncomputable section
variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
  [FiniteDimensional L V]

theorem idempotent_trace_range (P : V →ₗ[L] V) (hP : P.comp P = P) :
    LinearMap.trace L V P = (Module.finrank L P.range : L) := by
  have hleft : P.range.subtype.comp P.rangeRestrict = P := by
    ext v
    rfl
  have hright : P.rangeRestrict.comp P.range.subtype = LinearMap.id := by
    ext x
    apply Subtype.ext
    obtain ⟨v,hv⟩ := x.property
    change P (x : V) = (x : V)
    rw [← hv]
    exact congrArg (fun f : V →ₗ[L] V => f v) hP
  calc
    LinearMap.trace L V P =
      LinearMap.trace L V (P.range.subtype.comp P.rangeRestrict) := by rw [hleft]
    _ = LinearMap.trace L P.range (P.rangeRestrict.comp P.range.subtype) :=
      LinearMap.trace_comp_comm' P.rangeRestrict P.range.subtype
    _ = (Module.finrank L P.range : L) := by rw [hright,LinearMap.trace_id]

theorem idempotent_rank_two [CharZero L] (P : V →ₗ[L] V)
    (hP : P.comp P = P) (ht : LinearMap.trace L V P = 2) :
    Module.finrank L P.range = 2 := by
  have h := (idempotent_trace_range P hP).symm.trans ht
  exact_mod_cast h

variable {G : Type*} [CommGroup G] [Fintype G]

theorem character_projector_rank_two [CharZero L]
    (chi : G →* Lˣ) (rho : Representation L G V)
    (hcard : (Fintype.card G : L) ≠ 0)
    (htrace : ((Fintype.card G : L)⁻¹) *
      (∑ g : G, ((chi g : L)⁻¹) * LinearMap.trace L V (rho g)) = 2) :
    Module.finrank L (ArchivePrimitiveProjectors.characterProjector chi rho).range = 2 := by
  apply idempotent_rank_two
  · exact ArchivePrimitiveProjectors.projector_idempotent chi rho hcard
  · simpa [ArchivePrimitiveProjectors.characterProjector,map_sum,smul_eq_mul] using htrace

end
end PaperIII.PrimitiveRankTrace
