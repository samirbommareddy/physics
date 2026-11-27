import MathProver.Problems.MaxwellFiveEqualCharges.Milestone

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Gradient
noncomputable section

def weight (p : Space) (j : Fin 5) : ℝ := (dist p (a j))⁻¹ ^ 3

theorem weight_pos {p : Space} (hp : p ∈ equilibria q a) (j : Fin 5) :
    0 < weight p j := by
  have hd := dist_pos.mpr (fun h => hp.1 ⟨j, h.symm⟩ : p ≠ a j)
  unfold weight
  positivity

theorem equilibrium_balance {p : Space} (hp : p ∈ equilibria q a) (k : Fin 3) :
    (∑ j, weight p j) * p k = ∑ j, weight p j * a j k := by
  have h := inner_gradient_left (f := potential q a) (x := p)
    (y := EuclideanSpace.single k 1)
  rw [hp.2] at h
  unfold q at h
  rw [(unit_potential_derivative a p hp.1).fderiv] at h
  simp [EuclideanSpace.inner_single_right, weight, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib] at h ⊢
  linarith

theorem equilibrium_coordinate_bounds {p : Space} (hp : p ∈ equilibria q a)
    (k : Fin 3) {l u : ℝ} (hl : ∀ j, l ≤ a j k) (hu : ∀ j, a j k ≤ u) :
    l ≤ p k ∧ p k ≤ u := by
  have hW : 0 < ∑ j, weight p j := Finset.sum_pos (fun j _ => weight_pos hp j) Finset.univ_nonempty
  constructor
  · apply le_of_mul_le_mul_left _ hW
    rw [equilibrium_balance hp k, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (weight_pos hp j).le
  · apply le_of_mul_le_mul_left _ hW
    rw [equilibrium_balance hp k, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (weight_pos hp j).le

private theorem two_positive_roots {W C : ℝ} (hW : 0 < W) :
    let P := fun t : ℝ => W*t^5-C*t^3+3
    ∀ {d e f : ℝ}, 0 < d → d < e → e < f → P d = 0 → P e = 0 → P f = 0 → False := by
  intro P d e f hd hde hef hd' he' hf'
  have crit {x y : ℝ} (hxy : x < y) (hx : 0 < x) (h : P x = P y) :
      ∃ t ∈ Set.Ioo x y, 5*W*t^2 = 3*C := by
    have deriv (t : ℝ) : HasDerivAt P (t^2*(5*W*t^2-3*C)) t := by
      dsimp [P]
      convert ((((hasDerivAt_id t).pow 5).const_mul W).sub
        (((hasDerivAt_id t).pow 3).const_mul C)).add_const 3 using 1 <;> simp; ring
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero hxy
      (fun s _ => (deriv s).continuousAt.continuousWithinAt) h (fun s _ => deriv s)
    exact ⟨t,ht,sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left
      (pow_ne_zero _ (hx.trans ht.1).ne'))⟩
  obtain ⟨s, hs, hs'⟩ := crit hde hd (hd'.trans he'.symm)
  obtain ⟨t, ht, ht'⟩ := crit hef (hd.trans hde) (he'.trans hf'.symm)
  have hst := hs.2.trans ht.1
  have hlt := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [hs.1]) hst)
    (mul_pos (by norm_num : (0:ℝ)<5) hW)
  linarith

theorem equilibrium_mirror_rectangle {p : Space} (hp : p ∈ equilibria q a) :
    (-(1/2) ≤ p 0 ∧ p 0 ≤ 1) ∧ (-(9/8) ≤ p 2 ∧ p 2 ≤ 9/8) := by
  constructor <;> apply equilibrium_coordinate_bounds hp <;> intro j <;>
    fin_cases j <;> norm_num [a]

/-- Two equatorial sites have equal distances at every critical point. Their
perpendicular bisector is one of the three vertical reflection planes. -/
theorem equilibrium_on_bisector {p : Space} (hp : p ∈ equilibria q a) :
    dist p (a 0) = dist p (a 1) ∨ dist p (a 1) = dist p (a 2) ∨
      dist p (a 2) = dist p (a 0) := by
  let W := ∑ j, weight p j
  let D (i : Fin 5) := dist p (a i)
  have pos (i) : 0 < D i := dist_pos.mpr (fun h => hp.1 ⟨i,h.symm⟩)
  have hW : 0 < W := Finset.sum_pos (fun j _ => weight_pos hp j) Finset.univ_nonempty
  have hx := equilibrium_balance hp 0
  have hy := equilibrium_balance hp 1
  change W * p 0 = _ at hx
  change W * p 1 = _ at hy
  norm_num [Fin.sum_univ_succ, a] at hx hy
  have ds (i) : D i ^ 2 = ∑ k, (p k - a i k)^2 := by
    simp [D, EuclideanSpace.dist_sq_eq, Real.dist_eq]
  let C := W * D 0 ^ 2 + 3 * weight p 0
  let P := fun t : ℝ => W*t^5-C*t^3+3
  have root (i : Fin 5) (hi : W * D i ^ 2 + 3 * weight p i = C) : P (D i) = 0 := by
    dsimp [P]
    rw [← hi]
    change W * D i ^ 5 - (W * D i ^ 2 + 3 * (D i)⁻¹^3) * D i ^ 3 + 3 = 0
    field_simp [(pos i).ne']
    ring
  have h0 := root 0 rfl
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h1 : P (D 1) = 0 := by
    apply root
    dsimp only [C]
    rw [ds, ds]
    norm_num [Fin.sum_univ_three, a]
    linear_combination 3*hx - Real.sqrt 3*hy +
      (W/4 - weight p 1/2 + weight p 2/2)*hsq
  have h2 : P (D 2) = 0 := by
    apply root
    dsimp only [C]
    rw [ds, ds]
    norm_num [Fin.sum_univ_three, a]
    linear_combination 3*hx + Real.sqrt 3*hy +
      (W/4 + weight p 1/2 - weight p 2/2)*hsq
  change D 0 = D 1 ∨ D 1 = D 2 ∨ D 2 = D 0
  by_contra! h
  have no {i j k : Fin 5} := @two_positive_roots W C hW (D i) (D j) (D k) (pos i)
  rcases lt_or_gt_of_ne h.1 with h01 | h10 <;>
    rcases lt_or_gt_of_ne h.2.1 with h12 | h21 <;>
    rcases lt_or_gt_of_ne h.2.2 with h20 | h02 <;>
    first | exact no h01 h12 h0 h1 h2 | exact no h12 h20 h1 h2 h0
          | exact no h20 h01 h2 h0 h1 | exact no h10 h02 h1 h0 h2
          | exact no h02 h21 h0 h2 h1 | exact no h21 h10 h2 h1 h0

theorem equilibrium_transverse_bounds {p : Space} (hp : p ∈ equilibria q a) :
    -(Real.sqrt 3 / 2) ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 / 2 := by
  apply equilibrium_coordinate_bounds hp
  all_goals intro j; fin_cases j <;> norm_num [a] <;> positivity

/-- Once the upper bound is checked, the established lower bound also forces
nondegeneracy at every equilibrium. -/
theorem claimB_of_upper_bound (ha : ClaimA) (hu : (equilibria q a).encard ≤ 18) : ClaimB := by
  have hs : nondegenerateEquilibria q a ⊆ equilibria q a := fun _ hx => hx.1
  have hf := Set.finite_of_encard_le_coe (k := 18) hu
  have he := hf.eq_of_subset_of_encard_le' hs (hu.trans ha)
  exact ⟨positions_injective, fun _ => one_ne_zero, fun x hx =>
    (show x ∈ nondegenerateEquilibria q a from he.symm ▸ hx).2,
    le_antisymm hu (ha.trans (Set.encard_mono hs))⟩

end
end MathProver.Problems.MaxwellFiveEqualCharges
