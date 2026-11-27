import MathProver.Problems.MaxwellFiveEqualCharges.Axis
namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section
theorem invSqrt_bounds {s l u : ℝ} (hs : 0 < s) (hl : 0 < l) (hu : 0 < u)
    (hlo : s*l^2 ≤ 1) (hhi : 1 ≤ s*u^2) :
    (Real.sqrt s)⁻¹ ∈ Set.Icc l u :=
  ⟨(le_inv_comm₀ hl (Real.sqrt_pos.2 hs)).2
      (Real.sqrt_le_iff.2 ⟨(inv_pos.2 hl).le, by rw [inv_pow, inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hl)]; exact hlo⟩),
    (inv_le_comm₀ (Real.sqrt_pos.2 hs) hu).2 (Real.le_sqrt_of_sq_le (by rw [inv_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos hu)]; simpa [mul_comm] using hhi))⟩

abbrev leftEnd : ℝ := -0.017121
abbrev rightEnd : ℝ := -0.017119

private theorem half_decimal : (1/2 : ℝ) = 0.5 := by norm_num
private theorem triangle_decimal : (3/4 : ℝ) = 0.75 := by norm_num
private theorem height_decimal : (81/64 : ℝ) = 1.265625 := by norm_num

theorem left_sign : 0 < fieldX leftEnd := by
  let t : ℝ := leftEnd
  change 0 < fieldX t
  have ht : t ∈ Set.Icc (-0.017121) (-0.017121) := by constructor <;> norm_num [t, leftEnd]
  have hA : uA t ∈ Set.Icc (0.9831671942) (0.9831671947) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sA; dyadic_interval [prec := 64])
  have hB : uB t ∈ Set.Icc (1.0085216383) (1.0085216388) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sB; simp only [half_decimal, triangle_decimal]; dyadic_interval [prec := 64])
  have hC : uC t ∈ Set.Icc (0.8887859697) (0.8887859702) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sC; simp only [height_decimal]; dyadic_interval [prec := 64])
  unfold fieldX
  rw [half_decimal]
  dyadic_interval [prec := 64]

theorem right_sign : fieldX rightEnd < 0 := by
  let t : ℝ := rightEnd
  change fieldX t < 0
  have ht : t ∈ Set.Icc (-0.017119) (-0.017119) := by constructor <;> norm_num [t, rightEnd]
  have hA : uA t ∈ Set.Icc (0.9831691275) (0.983169128) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sA; dyadic_interval [prec := 64])
  have hB : uB t ∈ Set.Icc (1.0085206477) (1.0085206482) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sB; simp only [half_decimal, triangle_decimal]; dyadic_interval [prec := 64])
  have hC : uC t ∈ Set.Icc (0.8887859937) (0.8887859942) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sC; simp only [height_decimal]; dyadic_interval [prec := 64])
  unfold fieldX
  rw [half_decimal]
  dyadic_interval [prec := 64]

theorem diagonal_bounds (t : ℝ) (ht : t ∈ Set.Icc leftEnd rightEnd) :
    hxAxis t < -0.09 ∧ 0.28 < hyAxis t ∧ hzAxis t < -0.19 := by
  change t ∈ Set.Icc (-0.017121) (-0.017119) at ht
  have hA : uA t ∈ Set.Icc (0.9831671942) (0.983169128) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sA; dyadic_interval [prec := 64])
  have hB : uB t ∈ Set.Icc (1.0085206477) (1.0085216388) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sB; simp only [half_decimal, triangle_decimal]; dyadic_interval [prec := 64])
  have hC : uC t ∈ Set.Icc (0.8887859697) (0.8887859942) := by
    apply invSqrt_bounds
    all_goals first | positivity | (unfold sC; simp only [height_decimal]; dyadic_interval [prec := 64])
  unfold hxAxis hyAxis hzAxis
  simp only [half_decimal, triangle_decimal, height_decimal]
  dyadic_interval [prec := 64]

theorem axis_root_exists : ∃ t ∈ Set.Icc leftEnd rightEnd, fieldX t = 0 := by
  have hc : ContinuousOn fieldX (Set.Icc leftEnd rightEnd) := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := by have := ht.2; unfold rightEnd at this; linarith
    have hA : Real.sqrt (sA t) ≠ 0 := Real.sqrt_ne_zero'.2 (sq_pos_of_ne_zero ht1)
    have hB : Real.sqrt (sB t) ≠ 0 := Real.sqrt_ne_zero'.2 (by unfold sB; positivity)
    have hC : Real.sqrt (sC t) ≠ 0 := Real.sqrt_ne_zero'.2 (by unfold sC; positivity)
    apply ContinuousAt.continuousWithinAt
    have ca : ContinuousAt uA t :=
      ((show ContinuousAt sA t by unfold sA; fun_prop).sqrt).inv₀ hA
    have cb : ContinuousAt uB t :=
      ((show ContinuousAt sB t by unfold sB; fun_prop).sqrt).inv₀ hB
    have cc : ContinuousAt uC t :=
      ((show ContinuousAt sC t by unfold sC; fun_prop).sqrt).inv₀ hC
    have idc : ContinuousAt (fun z : ℝ => z) t := continuousAt_id
    exact ((((idc.sub continuousAt_const).neg.mul (ca.pow 3)).sub
      ((continuousAt_const.mul (idc.add continuousAt_const)).mul (cb.pow 3))).sub
      ((continuousAt_const.mul idc).mul (cc.pow 3)))
  exact intermediate_value_Icc' (by norm_num [leftEnd,rightEnd]) hc
    ⟨right_sign.le, left_sign.le⟩


end
end MathProver.Problems.MaxwellFiveEqualCharges
