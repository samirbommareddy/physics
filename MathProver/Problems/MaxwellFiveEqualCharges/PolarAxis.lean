import MathProver.Problems.MaxwellFiveEqualCharges.AxisBounds

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Gradient RealInnerProductSpace
noncomputable section

def pole (z : ℝ) : Space := !₂[0,0,z]
def triInv (z : ℝ) := (Real.sqrt (1 + z^2))⁻¹
def topInv (z : ℝ) := (Real.sqrt ((z - 1.125)^2))⁻¹
def botInv (z : ℝ) := (Real.sqrt ((z + 1.125)^2))⁻¹
def polarField (z : ℝ) :=
  -3*z*triInv z^3 - (z-1.125)*topInv z^3 - (z+1.125)*botInv z^3
def polarTrans (z : ℝ) :=
  4.5*triInv z^5 - (3*triInv z^3 + topInv z^3 + botInv z^3)
def polarLong (z : ℝ) :=
  3*(3*z^2*triInv z^5 + (z-1.125)^2*topInv z^5 + (z+1.125)^2*botInv z^5) -
    (3*triInv z^3 + topInv z^3 + botInv z^3)

private theorem radii (z : ℝ) (j : Fin 5) :
    (dist (pole z) (a j))⁻¹ = ![triInv z,triInv z,triInv z,topInv z,botInv z] j := by
  fin_cases j <;>
    simp [EuclideanSpace.dist_eq, pole, a, Real.dist_eq, Fin.sum_univ_three,
      triInv, topInv, botInv, div_pow] <;>
    norm_num

private theorem avoids (z : ℝ) (hz : z ∈ Set.Icc 0.14606 0.14607) : pole z ∉ Set.range a := by
  rintro ⟨j,h⟩
  have h2 := congrArg (fun p : Space => p 2) h
  have := hz.1
  have := hz.2
  fin_cases j <;> norm_num [a, pole] at h2 <;> linarith

private theorem field (z : ℝ) (hz : z ∈ Set.Icc 0.14606 0.14607) (v : Space) :
    fderiv ℝ (potential q a) (pole z) v = polarField z * v 2 := by
  unfold q
  rw [(unit_potential_derivative a _ (avoids z hz)).fderiv]
  simp only [radii]
  simp [polarField, Fin.sum_univ_succ, PiLp.inner_apply, a, pole]
  ring

private theorem hessian (z : ℝ) (hz : z ∈ Set.Icc 0.14606 0.14607) (v w : Space) :
    iteratedFDeriv ℝ 2 (potential q a) (pole z) ![v,w] =
      polarTrans z * v 0 * w 0 + polarTrans z * v 1 * w 1 + polarLong z * v 2 * w 2 := by
  unfold q
  rw [unit_hessian a _ _ _ (avoids z hz)]
  simp only [radii]
  simp [polarTrans, polarLong, Fin.sum_univ_succ, PiLp.inner_apply, a, pole]
  ring_nf
  norm_num
  ring

private theorem left (z : ℝ) (hz : z ∈ Set.Icc 0.14606 0.14606) :
    polarField z < 0 := by
  have htriInv : triInv z ∈ Set.Icc 0.98950092931 0.98950092934 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have htopInv : topInv z ∈ Set.Icc 1.02151306514 1.02151306517 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hbotInv : botInv z ∈ Set.Icc 0.78674492155 0.78674492158 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  unfold polarField
  dyadic_interval [prec := 64]

private theorem right (z : ℝ) (hz : z ∈ Set.Icc 0.14607 0.14607) :
    0 < polarField z := by
  have htriInv : triInv z ∈ Set.Icc 0.98949951419 0.98949951422 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have htopInv : topInv z ∈ Set.Icc 1.02152350013 1.02152350016 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hbotInv : botInv z ∈ Set.Icc 0.78673873192 0.78673873195 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  unfold polarField
  dyadic_interval [prec := 64]

private theorem bounds (z : ℝ) (hz : z ∈ Set.Icc 0.14606 0.14607) :
    polarTrans z < 0 ∧ 0 < polarLong z := by
  have htriInv : triInv z ∈ Set.Icc 0.98949951419 0.98950092934 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have htopInv : topInv z ∈ Set.Icc 1.02151306514 1.02152350016 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hbotInv : botInv z ∈ Set.Icc 0.78673873192 0.78674492158 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  unfold polarTrans polarLong
  dyadic_interval [prec := 64]

theorem positive_pole : ∃ z ∈ Set.Icc 0.14606 0.14607,
    pole z ∈ nondegenerateEquilibria q a := by
  have hc : ContinuousOn polarField (Set.Icc 0.14606 0.14607) := by
    intro z hz
    have ht : Real.sqrt ((z-1.125)^2) ≠ 0 := Real.sqrt_ne_zero'.2
      (sq_pos_of_ne_zero (by have := hz.2; linarith))
    have hb : Real.sqrt ((z+1.125)^2) ≠ 0 := Real.sqrt_ne_zero'.2
      (sq_pos_of_ne_zero (by have := hz.1; linarith))
    have ha : Real.sqrt (1+z^2) ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    have ca : ContinuousAt triInv z :=
      (show ContinuousAt (fun t : ℝ => 1+t^2) z by fun_prop).sqrt.inv₀ ha
    have ct : ContinuousAt topInv z :=
      (show ContinuousAt (fun t : ℝ => (t-1.125)^2) z by fun_prop).sqrt.inv₀ ht
    have cb : ContinuousAt botInv z :=
      (show ContinuousAt (fun t : ℝ => (t+1.125)^2) z by fun_prop).sqrt.inv₀ hb
    have ci : ContinuousAt (fun t : ℝ => t) z := continuousAt_id
    exact ((((continuousAt_const.mul ci).mul (ca.pow 3)).sub
      ((ci.sub continuousAt_const).mul (ct.pow 3))).sub
      ((ci.add continuousAt_const).mul (cb.pow 3)))
  obtain ⟨z, hz, hf⟩ := intermediate_value_Icc (by norm_num : (0.14606:ℝ) ≤ 0.14607) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨(left _ ⟨le_rfl,le_rfl⟩).le, (right _ ⟨le_rfl,le_rfl⟩).le⟩)
  refine ⟨z, hz, ⟨avoids z hz, ?_⟩, ?_⟩
  · have hd : fderiv ℝ (potential q a) (pole z) = 0 := by
      ext v
      simp [field z hz, hf]
    simp [gradient, hd]
  · obtain ⟨ht,hl⟩ := bounds z hz
    intro v hv
    by_contra! h
    apply hv
    ext j
    have hj := h (EuclideanSpace.single j 1)
    rw [hessian z hz] at hj
    fin_cases j <;> simpa [ht.ne, hl.ne'] using hj

end
end MathProver.Problems.MaxwellFiveEqualCharges
