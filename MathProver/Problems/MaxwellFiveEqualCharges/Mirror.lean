import MathProver.Problems.MaxwellFiveEqualCharges.Milestone

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Gradient RealInnerProductSpace
noncomputable section

def mirror (x z : ℝ) : Space := !₂[x,0,z]
def mirrorA (x z : ℝ) := (Real.sqrt ((x-1)^2+z^2))⁻¹
def mirrorB (x z : ℝ) := (Real.sqrt ((x+0.5)^2+0.75+z^2))⁻¹
def mirrorC (x z : ℝ) := (Real.sqrt (x^2+(z-1.125)^2))⁻¹
def mirrorD (x z : ℝ) := (Real.sqrt (x^2+(z+1.125)^2))⁻¹

def mirrorGx (x z : ℝ) := -(x-1)*mirrorA x z^3 - 2*(x+0.5)*mirrorB x z^3 -
  x*(mirrorC x z^3 + mirrorD x z^3)
def mirrorGz (x z : ℝ) := -z*(mirrorA x z^3 + 2*mirrorB x z^3) -
  (z-1.125)*mirrorC x z^3 - (z+1.125)*mirrorD x z^3
def mirrorTraceTerm (x z : ℝ) := mirrorA x z^3 + 2*mirrorB x z^3 + mirrorC x z^3 + mirrorD x z^3
def mirrorXX (x z : ℝ) := 3*((x-1)^2*mirrorA x z^5 + 2*(x+0.5)^2*mirrorB x z^5 +
  x^2*(mirrorC x z^5+mirrorD x z^5)) - mirrorTraceTerm x z
def mirrorYY (x z : ℝ) := 4.5*mirrorB x z^5 - mirrorTraceTerm x z
def mirrorZZ (x z : ℝ) := 3*(z^2*(mirrorA x z^5+2*mirrorB x z^5) +
  (z-1.125)^2*mirrorC x z^5 + (z+1.125)^2*mirrorD x z^5) - mirrorTraceTerm x z
def mirrorXZ (x z : ℝ) := 3*(z*((x-1)*mirrorA x z^5+2*(x+0.5)*mirrorB x z^5) +
  x*((z-1.125)*mirrorC x z^5+(z+1.125)*mirrorD x z^5))

private theorem radii (x z : ℝ) (j : Fin 5) : (dist (mirror x z) (a j))⁻¹ =
    ![mirrorA x z, mirrorB x z, mirrorB x z, mirrorC x z, mirrorD x z] j := by
  fin_cases j <;>
    simp [EuclideanSpace.dist_eq, mirror, a, Real.dist_eq, Fin.sum_univ_three,
      mirrorA, mirrorB, mirrorC, mirrorD, div_pow] <;>
    congr 2 <;> ring

theorem mirror_field (x z : ℝ) (hs : mirror x z ∉ Set.range a) (v : Space) :
    fderiv ℝ (potential q a) (mirror x z) v = mirrorGx x z * v 0 + mirrorGz x z * v 2 := by
  unfold q
  rw [(unit_potential_derivative a _ hs).fderiv]
  simp only [radii]
  simp [mirrorGx, mirrorGz, Fin.sum_univ_succ, PiLp.inner_apply, a, mirror]
  ring

theorem mirror_hessian (x z : ℝ) (hs : mirror x z ∉ Set.range a) (v w : Space) :
    iteratedFDeriv ℝ 2 (potential q a) (mirror x z) ![v,w] =
      mirrorXX x z * v 0 * w 0 + mirrorYY x z * v 1 * w 1 + mirrorZZ x z * v 2 * w 2 +
      mirrorXZ x z * (v 0 * w 2 + v 2 * w 0) := by
  unfold q
  rw [unit_hessian a _ _ _ hs]
  simp only [radii]
  simp [mirrorXX, mirrorYY, mirrorZZ, mirrorXZ, mirrorTraceTerm, Fin.sum_univ_succ,
    PiLp.inner_apply, a, mirror]
  ring_nf
  norm_num
  ring

theorem mirror_mem (x z : ℝ) (hs : mirror x z ∉ Set.range a) (hx : mirrorGx x z = 0)
    (hz : mirrorGz x z = 0) (hy : mirrorYY x z ≠ 0)
    (hd : mirrorXX x z * mirrorZZ x z - mirrorXZ x z ^ 2 ≠ 0) :
    mirror x z ∈ nondegenerateEquilibria q a := by
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · have h : fderiv ℝ (potential q a) (mirror x z) = 0 := by
      ext v
      simp [mirror_field x z hs, hx, hz]
    simp [gradient, h]
  · intro v hv
    by_contra! hall
    have eqn (j : Fin 3) := hall (EuclideanSpace.single j 1)
    simp_rw [mirror_hessian x z hs] at eqn
    have h0 := eqn 0
    have h1 := eqn 1
    have h2 := eqn 2
    norm_num [hy] at h0 h1 h2
    have v0 : v 0 = 0 := (mul_eq_zero.mp (show
        (mirrorXX x z * mirrorZZ x z - mirrorXZ x z ^ 2) * v 0 = 0 by
      linear_combination (mirrorZZ x z)*h0 - (mirrorXZ x z)*h2)).resolve_left hd
    have v2 : v 2 = 0 := (mul_eq_zero.mp (show
        (mirrorXX x z * mirrorZZ x z - mirrorXZ x z ^ 2) * v 2 = 0 by
      linear_combination (mirrorXX x z)*h2 - (mirrorXZ x z)*h0)).resolve_left hd
    apply hv
    ext j
    fin_cases j <;> assumption

end
end MathProver.Problems.MaxwellFiveEqualCharges
