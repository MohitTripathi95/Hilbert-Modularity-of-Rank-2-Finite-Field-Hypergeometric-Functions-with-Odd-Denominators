import PaperIII.TrackHLabelledBetti
/-! The actual coefficient-labelled eigenspace, not an unlabelled Hodge
number argument. Real Frobenius preserves the eigenspace because the
coefficient action commutes with it. The motivic construction remains
the precise external GPRV input of the manuscript. -/
namespace PaperIII.LabelledProjectorComparison
noncomputable section
variable {E C V : Type*} [Field E] [Field C] [AddCommGroup V] [Module C V]

def labelled (a : E →+* Module.End C V) (sigma : E →+* C) : Submodule C V where
  carrier := {v | ∀ x, a x v = sigma x • v}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro u v hu hv x
    change a x (u+v) = sigma x • (u+v)
    rw [map_add,hu x,hv x,smul_add]
  smul_mem' := by
    intro c v hv x
    change a x (c • v) = sigma x • (c • v)
    rw [map_smul,hv x,smul_comm c (sigma x) v]

theorem labelled_stable (a : E →+* Module.End C V) (sigma : E →+* C)
    (F : Module.End C V) (hcomm : ∀ x v, a x (F v) = F (a x v))
    (v : V) (hv : v ∈ labelled a sigma) : F v ∈ labelled a sigma := by
  intro x
  change a x (F v) = sigma x • F v
  rw [hcomm,hv x,map_smul]

theorem projector_commutes_restriction (P F : Module.End C V)
    (hcomm : P*F = F*P) (v : V) (hv : P v = v) :
    P (F v) = F v := by
  have h := congrArg (fun f : Module.End C V => f v) hcomm
  change P (F v) = F (P v) at h
  rwa [hv] at h

end
end PaperIII.LabelledProjectorComparison
