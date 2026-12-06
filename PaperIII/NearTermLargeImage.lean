import Mathlib
/-! Lemma 59: perfect images survive restriction to a subgroup with
abelian quotient. Use the actual Mathlib SL2 commutator theorem. -/
namespace PaperIII.NearTermLargeImage
open scoped MatrixGroups
open Matrix
theorem perfect_subgroup_survives {G J : Type*} [Group G] [Group J]
    (rho : G →* J) (H : Subgroup G) (P : Subgroup J)
    (hH : commutator G ≤ H) (hP : ⁅P,P⁆ = P) (hlarge : P ≤ rho.range) :
    P ≤ H.map rho := by
  calc
    P = ⁅P,P⁆ := hP.symm
    _ ≤ ⁅rho.range,rho.range⁆ := Subgroup.commutator_mono hlarge hlarge
    _ = (commutator G).map rho := by
      rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top]
    _ ≤ H.map rho := Subgroup.map_mono hH

theorem sl2_perfect_of_card {K : Type*} [Field K] [Fintype K]
    (hk : 3 < Fintype.card K) : commutator SL(2,K) = ⊤ := by
  classical
  have hex : ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
    by_contra! h
    have hs : (Finset.univ : Finset K) ⊆ {0,1,-1} := by
      intro a _
      rcases eq_or_ne a 0 with ha | ha
      · simp [ha]
      rcases eq_or_ne a 1 with hb | hb
      · simp [hb]
      simp [h a ha hb]
    have hc := Finset.card_le_card hs
    rw [Finset.card_univ] at hc
    have h1 := Finset.card_insert_le (0:K) ({1,-1}:Finset K)
    have h2 := Finset.card_insert_le (1:K) ({-1}:Finset K)
    rw [Finset.card_singleton] at h2
    omega
  obtain ⟨a,ha,hb,hc⟩ := hex
  apply Matrix.SL2.commutator_eq_top ha
  intro h
  exact (sq_eq_one_iff.mp h).elim hb hc

theorem sl2_image_perfect {K J : Type*} [Field K] [Fintype K] [Group J]
    (hk : 3 < Fintype.card K) (i : SL(2,K) →* J) :
    ⁅i.range,i.range⁆ = i.range := by
  have h := congrArg (Subgroup.map i) (sl2_perfect_of_card hk)
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.map_top] at h
  exact h

theorem sl2_survives_abelian_restriction {K G J : Type*}
    [Field K] [Fintype K] [Group G] [Group J]
    (hk : 3 < Fintype.card K) (i : SL(2,K) →* J)
    (rho : G →* J) (H : Subgroup G) (hH : commutator G ≤ H)
    (hi : i.range ≤ rho.range) : i.range ≤ H.map rho :=
  perfect_subgroup_survives rho H i.range hH (sl2_image_perfect hk i) hi
end PaperIII.NearTermLargeImage
