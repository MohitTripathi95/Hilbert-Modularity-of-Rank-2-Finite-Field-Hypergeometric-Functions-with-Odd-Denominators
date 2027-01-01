import PaperIII.FinalResidualDescent
import PaperIII.RankTwoBrauerNesbitt
/-! Combine the rank-two comparison over the actual common restriction
with quadratic Schur descent. Arithmetic trace identification over the
cyclotomic field and the Hecke-character realization remain open. -/
namespace PaperIII.EdgeDescentAssembly
open scoped MonoidAlgebra
noncomputable section
variable {k G Q V : Type*} [Field k] [IsAlgClosed k] [Group G] [Group Q]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]

theorem edge_from_restriction_coefficients
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (r s : Representation k G V) (hd : Module.finrank k V = 2)
    [Representation.IsIrreducible (show Representation k q.ker V from r.comp q.ker.subtype)]
    [Representation.IsSemisimpleRepresentation (show Representation k q.ker V from s.comp q.ker.subtype)]
    (ht : ∀ g : q.ker, (show Representation k q.ker V from r.comp q.ker.subtype).character g =
      (show Representation k q.ker V from s.comp q.ker.subtype).character g)
    (hdet : ∀ g : q.ker, (r g.val).det = (s g.val).det) :
    ∃ (chi : G →* kˣ) (e : V ≃ₗ[k] V),
      (chi = 1 ∨ chi = (FinalDescent.signCharacter (K := k) hQ).comp q) ∧
      ∀ g v, r g (e v) = (chi g : k) • e (s g v) := by
  let rr : Representation k q.ker V := r.comp q.ker.subtype
  let ss : Representation k q.ker V := s.comp q.ker.subtype
  letI : Representation.IsIrreducible rr := inferInstanceAs
    (Representation.IsIrreducible (show Representation k q.ker V from r.comp q.ker.subtype))
  letI : Representation.IsSemisimpleRepresentation ss := inferInstanceAs
    (Representation.IsSemisimpleRepresentation (show Representation k q.ker V from s.comp q.ker.subtype))
  letI : IsSemisimpleModule k[q.ker] ss.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ss).mp inferInstance
  obtain ⟨j⟩ := RankTwoBrauerNesbitt.iso_if_source_irreducible rr ss hd hd ht hdet
  let e := j.symm.toLinearEquiv
  have he (h : q.ker) (v : V) : e (s h.val v) = r h.val (e v) := by
    exact Representation.IntertwiningMap.isIntertwining ss rr j.symm.toIntertwiningMap h v
  obtain ⟨chi,hchi,h⟩ := FinalResidualDescent.residual_quotient_descent q hq hQ r s e he
  exact ⟨chi,e,hchi,h⟩

end
end PaperIII.EdgeDescentAssembly
