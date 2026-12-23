import Mathlib

/-! Revised Lemma 2.10: common eigenvector and actual sign character
for a representation of a finite elementary abelian 2-group.
This is the linear-algebra step to apply to the restricted Hom-space;
construction of the quotient action and the irreducibility argument
are separate obligations. Candidate pending compilation. -/
namespace PaperIII.ElementaryAbelianDescent
noncomputable section
variable {K M I : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Commuting involutions have a common sign eigenvector, even in
characteristic two. No algebraic closure or choice of a diagonal basis
is necessary. -/
theorem common_sign_vector_finset
    (A : I → M →ₗ[K] M)
    (hinv : ∀ i x, A i (A i x) = x)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (hne : ∃ x : M, x ≠ 0) (s : Finset I) :
    ∃ x : M, x ≠ 0 ∧ ∀ i ∈ s, A i x = x ∨ A i x = -x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih
    by_cases hn : A a x = -x
    · refine ⟨x, hx, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr hn
      · exact hxs i hi
    · have hsum : x + A a x ≠ 0 := by
        intro h
        exact hn (eq_neg_of_add_eq_zero_right h)
      refine ⟨x + A a x, hsum, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · left
        rw [map_add, hinv, add_comm]
      · rcases hxs i hi with he | he
        · left
          rw [map_add, hcomm i a x, he]
        · right
          rw [map_add, hcomm i a x, he, map_neg, neg_add]

/-- The scalar on the common eigenline is a multiplicative character,
not an independently selected scalar for each group element. -/
theorem elementary_abelian_sign_character
    {Q : Type*} [CommGroup Q] [Fintype Q]
    (r : Representation K Q M) (hsq : ∀ q : Q, q * q = 1)
    (hne : ∃ x : M, x ≠ 0) :
    ∃ (x : M) (χ : Q →* K), x ≠ 0 ∧
      (∀ q, χ q = 1 ∨ χ q = -1) ∧
      ∀ q, r q x = χ q • x := by
  classical
  have hi (q : Q) (v : M) : r q (r q v) = v := by
    change (r q * r q) v = v
    rw [← map_mul, hsq, map_one]
    rfl
  have hc (a b : Q) (v : M) : r a (r b v) = r b (r a v) := by
    change (r a * r b) v = (r b * r a) v
    rw [← map_mul, ← map_mul, mul_comm a b]
  obtain ⟨x, hx, hsign⟩ :=
    common_sign_vector_finset (fun q : Q => r q) hi hc hne Finset.univ
  have hs (q : Q) : ∃ c : K, (c = 1 ∨ c = -1) ∧ r q x = c • x := by
    rcases hsign q (Finset.mem_univ q) with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  choose c hsignc he using hs
  have cancel {a b : K} (h : a • x = b • x) : a = b := by
    have hz : (a - b) • x = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)
  let χ : Q →* K :=
    { toFun := c
      map_one' := by
        apply cancel
        rw [← he 1, map_one, one_smul]
        rfl
      map_mul' := by
        intro a b
        apply cancel
        calc
          c (a * b) • x = r (a * b) x := (he _).symm
          _ = r a (r b x) := by rw [map_mul]; rfl
          _ = (c a * c b) • x := by
            rw [he b, map_smul, he a, smul_smul, mul_comm (c b) (c a)] }
  exact ⟨x, χ, hx, hsignc, he⟩


/-! Actual restricted Hom-space and quotient action for revised Lemma 2.10.
No irreducibility assumption on the restricted representations. -/
section RestrictedHom
variable {G Q V W : Type*} [Group G] [CommGroup Q]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (q : G →* Q) (r : Representation K G V) (s : Representation K G W)

def restrictedHom : Submodule K (V →ₗ[K] W) where
  carrier := {f | ∀ h : q.ker, ∀ v, f (r h v) = s h (f v)}
  zero_mem' := by simp
  add_mem' := by
    intro f t hf ht h v
    change f (r h v) + t (r h v) = s h (f v + t v)
    rw [hf h v, ht h v, map_add]
  smul_mem' := by
    intro c f hf h v
    change c • f (r h v) = s h (c • f v)
    rw [hf h v, map_smul]

private theorem rep_mul_apply {X : Type*} [AddCommGroup X] [Module K X]
    (a : Representation K G X) (g h : G) (x : X) :
    a (g*h) x = a g (a h x) := by
  rw [map_mul]
  rfl

def conjugateHom (g : G) :
    restrictedHom q r s →ₗ[K] restrictedHom q r s where
  toFun f := ⟨(s g).comp (f.val.comp (r g⁻¹)), by
    intro h v
    let t : q.ker := ⟨g⁻¹ * h.val * g, by
      change q (g⁻¹ * h.val * g) = 1
      simp [show q h.val = 1 from h.property]⟩
    have h₁ : g⁻¹ * h.val = t.val * g⁻¹ := by dsimp [t]; group
    have h₂ : g * t.val = h.val * g := by dsimp [t]; group
    change s g (f.val (r g⁻¹ (r h v))) = s h (s g (f.val (r g⁻¹ v)))
    have hf : ∀ a : q.ker, ∀ x, f.val (r a x) = s a (f.val x) := f.property
    rw [← rep_mul_apply r, h₁, rep_mul_apply r, hf t,
      ← rep_mul_apply s, h₂, rep_mul_apply s]⟩
  map_add' f t := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change s g (f.val (r g⁻¹ v) + t.val (r g⁻¹ v)) = _
    exact map_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change s g (c • f.val (r g⁻¹ v)) = _
    exact map_smul _ _ _

private theorem conjugateHom_mul (g h : G) (f : restrictedHom q r s) :
    conjugateHom q r s (g*h) f =
      conjugateHom q r s g (conjugateHom q r s h f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change s (g*h) (f.val (r (g*h)⁻¹ v)) =
    s g (s h (f.val (r h⁻¹ (r g⁻¹ v))))
  rw [rep_mul_apply s, mul_inv_rev, rep_mul_apply r]

private theorem conjugateHom_kernel (g : G) (hg : q g = 1)
    (f : restrictedHom q r s) :
    conjugateHom q r s g f = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change s g (f.val (r g⁻¹ v)) = f.val v
  let h : q.ker := ⟨g⁻¹, by change q g⁻¹ = 1; simp [hg]⟩
  have hf : f.val (r g⁻¹ v) = s g⁻¹ (f.val v) := f.property h v
  rw [hf, ← rep_mul_apply s, mul_inv_cancel, map_one]
  rfl

private theorem conjugateHom_fibre (g h : G) (hh : q g = q h)
    (f : restrictedHom q r s) :
    conjugateHom q r s g f = conjugateHom q r s h f := by
  have hk : q (g⁻¹*h) = 1 := by simp [hh]
  have he : g * (g⁻¹*h) = h := by group
  conv_rhs => rw [← he, conjugateHom_mul, conjugateHom_kernel q r s _ hk]

/-- Actual quotient representation on restricted intertwiners. -/
def restrictedHomQuotientAction (hq : Function.Surjective q) :
    Representation K Q (restrictedHom q r s) where
  toFun a := conjugateHom q r s (hq a).choose
  map_one' := by
    apply LinearMap.ext
    intro f
    exact conjugateHom_kernel q r s _ (hq 1).choose_spec f
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    have h : q (hq (a*b)).choose = q ((hq a).choose * (hq b).choose) := by
      rw [(hq (a*b)).choose_spec, map_mul, (hq a).choose_spec, (hq b).choose_spec]
    exact (conjugateHom_fibre q r s _ _ h f).trans
      (conjugateHom_mul q r s _ _ f)

theorem restrictedHomQuotientAction_apply (hq : Function.Surjective q)
    (g : G) (f : restrictedHom q r s) :
    restrictedHomQuotientAction q r s hq (q g) f = conjugateHom q r s g f :=
  conjugateHom_fibre q r s _ _ (hq (q g)).choose_spec f

/-- The common eigenvector in the actual restricted Hom-space gives
a nonzero twisted intertwiner. Invertibility remains a separate step. -/
theorem exists_twisted_intertwiner [Fintype Q]
    (hq : Function.Surjective q) (hsq : ∀ a : Q, a*a = 1)
    (hne : ∃ f : restrictedHom q r s, f ≠ 0) :
    ∃ (f : V →ₗ[K] W) (χ : Q →* K), f ≠ 0 ∧
      (∀ a, χ a = 1 ∨ χ a = -1) ∧
      ∀ g v, s g (f v) = χ (q g) • f (r g v) := by
  obtain ⟨f, χ, hf, hχ, he⟩ :=
    elementary_abelian_sign_character (restrictedHomQuotientAction q r s hq) hsq hne
  refine ⟨f.val, χ, ?_, hχ, ?_⟩
  · intro hz
    apply hf
    apply Subtype.ext
    exact hz
  · intro g v
    have h := he (q g)
    rw [restrictedHomQuotientAction_apply q r s hq] at h
    have h' := congrArg (fun t : restrictedHom q r s => t.val (r g v)) h
    change s g (f.val (r g⁻¹ (r g v))) = χ (q g) • f.val (r g v) at h'
    rw [← rep_mul_apply r, inv_mul_cancel, map_one] at h'
    exact h'

/-- A character twist of the actual target representation. -/
def signTwist (χ : Q →* K) : Representation K G W where
  toFun g := χ (q g) • s g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change χ (q (g*h)) • s (g*h) v =
      χ (q g) • s g (χ (q h) • s h v)
    rw [map_mul q, map_mul χ, rep_mul_apply s, map_smul, smul_smul]

/-- From an isomorphism on the kernel and upstairs irreducibility, obtain
an actual twisted isomorphism in arbitrary finite dimension. -/
theorem exists_twisted_equiv [Fintype Q]
    [FiniteDimensional K V] [FiniteDimensional K W]
    [Representation.IsIrreducible r]
    (hq : Function.Surjective q) (hsq : ∀ a : Q, a*a = 1)
    (e : V ≃ₗ[K] W)
    (he : ∀ h : q.ker, ∀ v, e (r h v) = s h (e v)) :
    ∃ (χ : Q →* K) (T : V ≃ₗ[K] W),
      (∀ a, χ a = 1 ∨ χ a = -1) ∧
      ∀ g v, s g (T v) = χ (q g) • T (r g v) := by
  letI : IsSimpleModule (MonoidAlgebra K G) r.asModule :=
    inferInstance
  letI : Nontrivial r.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra K G) r.asModule
  letI : Nontrivial V := r.asModuleEquiv.injective.nontrivial
  have hne : ∃ f : restrictedHom q r s, f ≠ 0 := by
    refine ⟨⟨e.toLinearMap, he⟩, ?_⟩
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hz' := congrArg (fun z : restrictedHom q r s => z.val v) hz
    exact hv (e.injective (by simpa using hz'))
  obtain ⟨f, χ, hf, hχ, htw⟩ :=
    exists_twisted_intertwiner q r s hq hsq hne
  have hsign (a : Q) : χ a * χ a = 1 := by
    rw [← map_mul, hsq, map_one]
  have hcomm (g : G) (v : V) :
      f (r g v) = signTwist q s χ g (f v) := by
    change f (r g v) = χ (q g) • s g (f v)
    rw [htw, smul_smul, hsign, one_smul]
  let I : r.IntertwiningMap (signTwist q s χ) :=
    ⟨f, by
      intro g
      apply LinearMap.ext
      exact hcomm g⟩
  have hi : Function.Injective f := by
    rcases Representation.IsIrreducible.injective_or_eq_zero I with h | h
    · exact h
    · exact False.elim (hf (congrArg (fun z : r.IntertwiningMap
        (signTwist q s χ) => z.toLinearMap) h))
  have hd : Module.finrank K V = Module.finrank K W := e.finrank_eq
  have hs : Function.Surjective f := by
    have hr : Module.finrank K (LinearMap.range f) = Module.finrank K W :=
      (LinearMap.finrank_range_of_inj hi).trans hd
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)
  let T := LinearEquiv.ofBijective f ⟨hi, hs⟩
  exact ⟨χ, T, hχ, htw⟩

end RestrictedHom

end
end PaperIII.ElementaryAbelianDescent
