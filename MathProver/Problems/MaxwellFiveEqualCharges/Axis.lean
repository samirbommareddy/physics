import MathProver.Problems.MaxwellFiveEqualCharges.Milestone

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section
def axis (t : ℝ) : Space := !₂[t, 0, 0]
def sA (t : ℝ) := (t - 1)^2
def sB (t : ℝ) := (t + 1/2)^2 + 3/4
def sC (t : ℝ) := t^2 + 81/64
def uA (t : ℝ) := (Real.sqrt (sA t))⁻¹
def uB (t : ℝ) := (Real.sqrt (sB t))⁻¹
def uC (t : ℝ) := (Real.sqrt (sC t))⁻¹

def fieldX (t : ℝ) :=
  -(t-1)*uA t^3 - 2*(t+1/2)*uB t^3 - 2*t*uC t^3
def hxAxis (t : ℝ) :=
  3*((t-1)^2*uA t^5 + 2*(t+1/2)^2*uB t^5 + 2*t^2*uC t^5) -
    (uA t^3 + 2*uB t^3 + 2*uC t^3)
def hyAxis (t : ℝ) := 3*(2*(3/4)*uB t^5) - (uA t^3 + 2*uB t^3 + 2*uC t^3)
def hzAxis (t : ℝ) := 3*(2*(81/64)*uC t^5) - (uA t^3 + 2*uB t^3 + 2*uC t^3)

theorem axis_radii (t : ℝ) (j : Fin 5) :
    (dist (axis t) (a j))⁻¹ = ![uA t,uB t,uB t,uC t,uC t] j := by
  fin_cases j <;>
    simp [EuclideanSpace.dist_eq, axis, a, Real.dist_eq, Fin.sum_univ_three,
      uA, uB, uC, sA, sB, sC, div_pow] <;>
    congr 2 <;> ring

theorem axis_avoids_sites (t : ℝ) (ht : t ≤ 0) : axis t ∉ Set.range a := by
  rintro ⟨j,h⟩
  have h0 := congrArg (fun x : Space => x 0) h
  have h1 := congrArg (fun x : Space => x 1) h
  have h2 := congrArg (fun x : Space => x 2) h
  fin_cases j <;> norm_num [a,axis] at *
  linarith

theorem axis_fderiv (t : ℝ) (ht : t ≤ 0) (v : Space) :
    fderiv ℝ (potential q a) (axis t) v = fieldX t * v 0 := by
  unfold q
  rw [(unit_potential_derivative a _ (axis_avoids_sites t ht)).fderiv]
  simp only [axis_radii]
  simp [fieldX, Fin.sum_univ_succ, PiLp.inner_apply, a, axis]
  ring

theorem axis_hessian (t : ℝ) (ht : t ≤ 0) (v w : Space) :
    iteratedFDeriv ℝ 2 (potential q a) (axis t) ![v,w] =
      hxAxis t * v 0 * w 0 + hyAxis t * v 1 * w 1 + hzAxis t * v 2 * w 2 := by
  unfold q
  rw [unit_hessian a _ _ _ (axis_avoids_sites t ht)]
  simp only [axis_radii]
  simp [hxAxis, hyAxis, hzAxis, Fin.sum_univ_succ, PiLp.inner_apply, a, axis]
  ring_nf
  norm_num
  ring

theorem axis_mem (t : ℝ) (ht : t ≤ 0) (hg : fieldX t = 0)
    (hx : hxAxis t ≠ 0) (hy : hyAxis t ≠ 0) (hz : hzAxis t ≠ 0) :
    axis t ∈ nondegenerateEquilibria q a := by
  refine ⟨⟨axis_avoids_sites t ht, ?_⟩, ?_⟩
  · have hd : fderiv ℝ (potential q a) (axis t) = 0 := by
      ext v
      simp [axis_fderiv t ht, hg]
    simp [gradient, hd]
  · intro v hv
    by_contra! hall
    apply hv
    ext j
    have h := hall (EuclideanSpace.single j 1)
    rw [axis_hessian t ht] at h
    fin_cases j <;> simpa [hx, hy, hz] using h

end
end MathProver.Problems.MaxwellFiveEqualCharges
