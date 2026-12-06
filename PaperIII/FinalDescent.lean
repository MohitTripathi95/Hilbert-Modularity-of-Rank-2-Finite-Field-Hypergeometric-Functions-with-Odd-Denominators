import PaperIII.Manuscript33
import PaperIII.ManuscriptFields
/-! Lemma 33: derive all quotient-character hypotheses from a genuine
surjective quotient of cardinality two, and specialize to the restriction
map of a finite quadratic Galois subextension. -/
namespace PaperIII.FinalDescent
noncomputable section
variable {Q G K V : Type*} [Group Q] [Group G] [Field K]
theorem two_elements (h : Nat.card Q = 2) :
    ∃ s : Q, s ≠ 1 ∧ ∀ x : Q, x = 1 ∨ x = s := by
  obtain ⟨s,hs,hu⟩ := (Nat.card_eq_two_iff' (1 : Q)).mp h
  exact ⟨s,hs,fun x => (eq_or_ne x 1).imp id (fun hx => hu x hx)⟩

def signCharacter (h : Nat.card Q = 2) : Q →* Kˣ := by
  classical
  refine { toFun := fun x => if x = 1 then 1 else -1
           map_one' := by simp
           map_mul' := ?_ }
  intro x y
  obtain ⟨s,hs,hu⟩ := two_elements h
  have hss : s*s=1 := by
    have hh : s ^ Nat.card Q = 1 := pow_card_eq_one'
    rw [h,pow_two] at hh
    exact hh
  rcases hu x with rfl | rfl <;> rcases hu y with rfl | rfl <;> simp [hs,hss]

theorem quadratic_quotient_descent [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (q : G →* Q) (hq : Function.Surjective q) (hQ : Nat.card Q = 2)
    (rho sigma : Representation K G V)
    [Representation.IsIrreducible (show Representation K q.ker V from rho.comp q.ker.subtype)]
    (e : V ≃ₗ[K] V) (he : ∀ h : q.ker, ∀ v, e (sigma h.val v) = rho h.val (e v)) :
    ∃ chi : G →* Kˣ, (chi = 1 ∨ chi = (signCharacter (K := K) hQ).comp q) ∧
      ∀ g v, rho g (e v) = (chi g : K) • e (sigma g v) := by
  classical
  obtain ⟨s,hs,hu⟩ := two_elements hQ
  obtain ⟨g₀,hg₀⟩ := hq s
  let delta : G →* Kˣ := (signCharacter hQ).comp q
  have hd (h : q.ker) : delta h = 1 := by
    change (if q h = 1 then 1 else -1) = 1
    have hh : q (h : G) = 1 := h.property
    rw [if_pos hh]
  have hsq (g : G) : g*g ∈ q.ker := by
    change q (g*g) = 1
    rw [map_mul]
    have hh : (q g) ^ Nat.card Q = 1 := pow_card_eq_one'
    rwa [hQ,pow_two] at hh
  have hdelta : delta g₀ = -1 := by
    change (if q g₀ = 1 then 1 else -1) = -1
    rw [hg₀,if_neg hs]
  have hcoset (g : G) : g ∈ q.ker ∨ g₀⁻¹*g ∈ q.ker := by
    rcases hu (q g) with h | h
    · exact Or.inl h
    · right
      change q (g₀⁻¹*g) = 1
      rw [map_mul,map_inv,hg₀,h,inv_mul_cancel]
  exact Manuscript33.quadratic_descent rho sigma q.ker e he delta hd hsq g₀ hdelta hcoset

theorem quadratic_galois_descent
    {A B Omega : Type*} [Field A] [Field B] [Field Omega]
    [Algebra A B] [Algebra A Omega] [Algebra B Omega] [IsScalarTower A B Omega]
    [FiniteDimensional A B] [IsGalois A B] [IsGalois A Omega]
    [IsAlgClosed K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (hdeg : Module.finrank A B = 2)
    (rho sigma : Representation K (Omega ≃ₐ[A] Omega) V)
    [Representation.IsIrreducible (show Representation K
      (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker V from
        rho.comp (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker.subtype)]
    (e : V ≃ₗ[K] V)
    (he : ∀ h : (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega)).ker,
      ∀ v, e (sigma h.val v) = rho h.val (e v)) :
    ∃ chi : (Omega ≃ₐ[A] Omega) →* Kˣ,
      (chi = 1 ∨ chi = (signCharacter (K := K)
        (show Nat.card (B ≃ₐ[A] B) = 2 from
          (IsGalois.card_aut_eq_finrank A B).trans hdeg)).comp
            (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))) ∧
      ∀ g v, rho g (e v) = (chi g : K) • e (sigma g v) := by
  exact quadratic_quotient_descent (AlgEquiv.restrictNormalHom (F := A) B (K₁ := Omega))
    (AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := B) Omega)
    ((IsGalois.card_aut_eq_finrank A B).trans hdeg) rho sigma e he

end
end PaperIII.FinalDescent
