import MathProver.Problems.MaxwellFiveEqualCharges.AxisBounds

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section

theorem nearby_nondegenerate : ∃ t ∈ Set.Icc leftEnd rightEnd,
    axis t ∈ nondegenerateEquilibria q a := by
  obtain ⟨t, ht, hg⟩ := axis_root_exists
  obtain ⟨hx, hy, hz⟩ := diagonal_bounds t ht
  exact ⟨t, ht, axis_mem t (ht.2.trans (by norm_num [rightEnd])) hg
    (by linarith) (by linarith) (by linarith)⟩

theorem origin_diagonal :
    hxAxis 0 = 139 / 1458 ∧ hyAxis 0 = 139 / 1458 ∧ hzAxis 0 = -139 / 729 := by
  norm_num [hxAxis, hyAxis, hzAxis, uA, uB, uC, sA, sB, sC, Real.sqrt_div]

theorem origin_nondegenerate : (0 : Space) ∈ nondegenerateEquilibria q a := by
  have h := axis_mem 0 le_rfl
  have ha : axis 0 = 0 := by ext i; fin_cases i <;> simp [axis]
  rw [← ha]
  obtain ⟨hx, hy, hz⟩ := origin_diagonal
  apply h <;> norm_num [fieldX, uA, uB, uC, sA, sB, sC, Real.sqrt_div, hx, hy, hz]

/-- Open rational boxes around the two certified equilibria. -/
def originBox : Set Space := {p | ∀ j, |p j| < 0.001}
def nearbyBox : Set Space := {p | p 0 ∈ Set.Ioo (-0.018) (-0.017) ∧
    |p 1| < 0.001 ∧ |p 2| < 0.001}

theorem first_milestone :
    Disjoint originBox nearbyBox ∧
    (0 : Space) ∈ originBox ∩ nondegenerateEquilibria q a ∧
    (nearbyBox ∩ nondegenerateEquilibria q a).Nonempty := by
  refine ⟨Set.disjoint_left.2 ?_, ⟨?_, origin_nondegenerate⟩, ?_⟩
  · intro p hp hq
    have h := (abs_lt.mp (hp 0)).1
    have h' := hq.1.2
    linarith
  · intro j
    norm_num
  · obtain ⟨t, ht, he⟩ := nearby_nondegenerate
    refine ⟨axis t, ?_, he⟩
    have hl := ht.1
    have hu := ht.2
    unfold leftEnd at hl
    unfold rightEnd at hu
    change (t ∈ Set.Ioo (-0.018) (-0.017)) ∧ |(0:ℝ)| < 0.001 ∧ |(0:ℝ)| < 0.001
    exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

end
end MathProver.Problems.MaxwellFiveEqualCharges
