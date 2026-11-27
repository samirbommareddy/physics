import MathProver.Problems.MaxwellFiveEqualCharges.Symmetry
import MathProver.Problems.MaxwellFiveEqualCharges.Mirror
import MathProver.Problems.MaxwellFiveEqualCharges.Six

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section

abbrev layer (z : ℝ) := nondegenerateEquilibria q a ∩ {p : Space | p 2 = z}
abbrev shell (z : ℝ) := nondegenerateEquilibria q a ∩ {p : Space | |p 2| = z}

theorem three_in_layer {x z : ℝ} (hx : 0 < x)
    (he : mirror x z ∈ nondegenerateEquilibria q a) : 3 ≤ (layer z).encard := by
  classical
  let p := mirror x z
  let r := rotate p
  let s := rotate r
  have pos := mul_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)) hx
  have h0 : p 1 = 0 := rfl
  have h1 : 0 < r 1 := by simp [r,p,mirror,rotate]; linarith
  have h2 : s 1 < 0 := by simp [s,r,p,mirror,rotate]; linarith
  have hpr : p ≠ r := by intro e; rw [← e,h0] at h1; linarith
  have hps : p ≠ s := by intro e; rw [← e,h0] at h2; linarith
  have hrs : r ≠ s := by intro e; rw [e] at h1; linarith
  let pts : Finset Space := {p,r,s}
  have hc : pts.card = 3 := by simp [pts,hpr,hps,hrs]
  have hsub : (↑pts : Set Space) ⊆ layer z := by
    intro v hv
    simp only [pts, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [⟨he,rfl⟩, ⟨rotate_mem he,rfl⟩, ⟨rotate_mem (rotate_mem he),rfl⟩]
  simpa [hc] using Set.encard_le_encard hsub

theorem six_in_shell {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (he : mirror x z ∈ nondegenerateEquilibria q a) : 6 ≤ (shell z).encard := by
  have h1 := three_in_layer hx he
  have h2 := three_in_layer (z := -z) hx (reflectZ_mem he)
  have hd : Disjoint (layer z) (layer (-z)) := by
    apply Set.disjoint_left.mpr
    intro p hp hn
    have eqn := hp.2.symm.trans hn.2
    linarith
  have hsub : layer z ∪ layer (-z) ⊆ shell z := by
    intro p h
    rcases h with h | h
    · exact ⟨h.1, by change |p 2| = z; rw [h.2, abs_of_pos hz]⟩
    · exact ⟨h.1, by change |p 2| = z; rw [h.2, abs_neg, abs_of_pos hz]⟩
  have h := (add_le_add h1 h2).trans ((Set.encard_union_eq hd).ge.trans (Set.encard_le_encard hsub))
  norm_num at h ⊢
  exact h

theorem claimA_of_mirror_roots {x z u w : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hz : 0.15 < z) (hw : z < w)
    (he : mirror x z ∈ nondegenerateEquilibria q a)
    (hf : mirror u w ∈ nondegenerateEquilibria q a) : ClaimA := by
  let low := nondegenerateEquilibria q a ∩ {p : Space | |p 2| ≤ 0.15}
  have d1 : Disjoint low (shell z) := by
    apply Set.disjoint_left.mpr
    intro p hp hn
    have e : |p 2| = z := hn.2
    linarith [show |p 2| ≤ 0.15 from hp.2]
  have d2 : Disjoint (low ∪ shell z) (shell w) := by
    apply Set.disjoint_left.mpr
    intro p hp hn
    have e : |p 2| = w := hn.2
    rcases hp with h | h
    · linarith [show |p 2| ≤ 0.15 from h.2]
    · linarith [show |p 2| = z from h.2]
  have hsub : (low ∪ shell z) ∪ shell w ⊆ nondegenerateEquilibria q a :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left) Set.inter_subset_left
  have h := Set.encard_le_encard hsub
  rw [Set.encard_union_eq d2, Set.encard_union_eq d1] at h
  have lower := (add_le_add (add_le_add six_low (six_in_shell hx (by linarith) he))
    (six_in_shell hu (by linarith) hf)).trans h
  unfold ClaimA
  norm_num at lower ⊢
  exact lower

end
end MathProver.Problems.MaxwellFiveEqualCharges
