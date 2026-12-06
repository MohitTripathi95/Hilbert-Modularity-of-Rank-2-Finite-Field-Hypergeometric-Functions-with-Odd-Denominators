import PaperIII.Manuscript33
import PaperIII.ManuscriptFields
/-! Lemma 34: actual chosen primitive root of the removed prime in
the full cyclotomic field, the quadratic extension theorem, and
the residual quadratic descent conclusion using actual Schur.
The semisimplified variant will be connected to the actual
composition-series interface in the next correspondence check. -/
namespace PaperIII.Manuscript34
open IntermediateField
noncomputable section

theorem prime_in_full (N ell : ℕ) [NeZero N] [NeZero ell] (hd : ell ∣ N) :
    ∃ w : ManuscriptFields.full N, IsPrimitiveRoot w ell := by
  let w : ManuscriptFields.full N := ⟨ManuscriptFields.zeta ell,
    ManuscriptFields.primitive_divisor_mem ell N hd⟩
  exact ⟨w,(ManuscriptFields.zeta_primitive ell).of_map_of_injective
    (f := (ManuscriptFields.full N).val) (ManuscriptFields.full N).val.injective⟩

theorem residual_quadratic_descent {K G V : Type*} [Field K] [IsAlgClosed K]
    [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (rho sigma : Representation K G V)
    (H : Subgroup G) [H.Normal]
    [Representation.IsIrreducible (show Representation K H V from rho.comp H.subtype)]
    (e : V ≃ₗ[K] V) (he : ∀ h : H, ∀ v, e (sigma h v) = rho h (e v))
    (delta : G →* Kˣ) (hd : ∀ h : H, delta h = 1)
    (hsq : ∀ g : G, g*g ∈ H) (g₀ : G) (hδ : delta g₀ = -1)
    (hcoset : ∀ g : G, g ∈ H ∨ g₀⁻¹*g ∈ H) :
    ∃ chi : G →* Kˣ, (chi = 1 ∨ chi = delta) ∧
      ∀ g v, rho g (e v) = (chi g : K) • e (sigma g v) :=
  Manuscript33.quadratic_descent rho sigma H e he delta hd hsq g₀ hδ hcoset

end
end PaperIII.Manuscript34
