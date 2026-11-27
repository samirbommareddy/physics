import MathProver.Problems.MaxwellFiveEqualCharges.Localization

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section

private theorem separated_sites {i j : Fin 5} (h : i ≠ j) : 1 ≤ dist (a i) (a j) := by
  suffices sq : 1 ≤ dist (a i) (a j) ^ 2 by
    nlinarith [show 0 ≤ dist (a i) (a j) from dist_nonneg]
  rw [EuclideanSpace.dist_sq_eq]
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) |
    norm_num [Fin.sum_univ_three, a, Real.dist_eq, sq_abs]
  all_goals first | nlinarith |
    (rw [abs_of_nonpos (by have := Real.sqrt_nonneg (3 : ℝ); linarith)]
     nlinarith [Real.sqrt_nonneg (3 : ℝ)])

private def force (p : Space) (i : Fin 5) := weight p i • (p - a i)

private theorem force_balance {p : Space} (hp : p ∈ equilibria q a) : ∑ i, force p i = 0 := by
  ext k
  have h := equilibrium_balance hp k
  simp [force, Fin.sum_univ_succ, mul_sub] at *
  linarith

private theorem force_norm {p : Space} (hp : p ∈ equilibria q a) (i : Fin 5) :
    ‖force p i‖ = 1 / dist p (a i) ^ 2 := by
  have hd := dist_pos.mpr (fun h => hp.1 ⟨i, h.symm⟩ : p ≠ a i)
  rw [force, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos hp i), ← dist_eq_norm]
  unfold weight
  field_simp

/-- Even the boundary of each radius-1/4 site ball is free of equilibria. -/
theorem equilibrium_site_clearance {p : Space} (hp : p ∈ equilibria q a) (i : Fin 5) :
    1/4 < dist p (a i) := by
  classical
  by_contra! near
  let others := Finset.univ.erase i
  have hb := Finset.sum_erase_add (s := Finset.univ) (force p) (Finset.mem_univ i)
  rw [force_balance hp] at hb
  have hn : ‖force p i‖ = ‖∑ j ∈ others, force p j‖ := by
    change ‖force p i‖ = ‖∑ j ∈ Finset.univ.erase i, force p j‖
    rw [eq_neg_of_add_eq_zero_left hb, norm_neg]
  have small (j) (hj : j ∈ others) : ‖force p j‖ ≤ 16/9 := by
    have sep := separated_sites (Finset.mem_erase.mp hj).1
    have tri := dist_triangle (a j) p (a i)
    rw [dist_comm (a j) p] at tri
    have far : 3/4 ≤ dist p (a j) := by linarith
    rw [force_norm hp, div_le_iff₀ (by positivity : 0 < dist p (a j)^2)]
    nlinarith [sq_nonneg (dist p (a j) - 3/4)]
  have upper := (norm_sum_le others (force p)).trans (Finset.sum_le_sum small)
  have card : others.card = 4 := by simp [others]
  simp [card] at upper
  rw [← hn, force_norm hp] at upper
  have hd := dist_pos.mpr (fun h => hp.1 ⟨i,h.symm⟩ : p ≠ a i)
  rw [div_le_iff₀ (by positivity)] at upper
  nlinarith [mul_nonneg (sub_nonneg.mpr near) (show 0 ≤ dist p (a i) + 1/4 by positivity)]

end
end MathProver.Problems.MaxwellFiveEqualCharges
