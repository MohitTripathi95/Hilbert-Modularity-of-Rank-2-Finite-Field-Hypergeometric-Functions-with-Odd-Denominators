import PaperIII.LabelledProjectorComparison
/-! Construct the restriction of real Frobenius to the actual labelled
coefficient eigenspace. The determinant proof is intrinsic to that
two-dimensional space and does not assume a chosen comparison basis.
The GPRV geometric realization itself is not constructed here. -/
namespace PaperIII.LabelledBettiInvolution
open LabelledProjectorComparison
noncomputable section
variable {E C V : Type*} [Field E] [Field C] [AddCommGroup V] [Module C V]

def labelledInvolution (a : E →+* Module.End C V) (sigma : E →+* C)
    (F : Module.End C V) (hc : ∀ x v, a x (F v) = F (a x v)) :
    Module.End C (labelled a sigma) :=
  F.restrict (fun v hv => labelled_stable a sigma F hc v hv)

theorem labelled_involution_square (a : E →+* Module.End C V) (sigma : E →+* C)
    (F : Module.End C V) (hc : ∀ x v, a x (F v) = F (a x v)) (hF : F*F = 1) :
    labelledInvolution a sigma F hc * labelledInvolution a sigma F hc = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change F (F (v:V)) = (v:V)
  exact congrArg (fun f : Module.End C V => f (v:V)) hF

theorem labelled_comparison_functorial {W : Type*} [AddCommGroup W] [Module C W]
    (a : E →+* Module.End C V) (b : E →+* Module.End C W) (sigma : E →+* C)
    (e : V ≃ₗ[C] W) (he : ∀ x v, e (a x v) = b x (e v))
    (v : V) (hv : v ∈ labelled a sigma) : e v ∈ labelled b sigma := by
  intro x
  change b x (e v) = sigma x • e v
  rw [← he,hv x,map_smul]

end
end PaperIII.LabelledBettiInvolution
