import MathProver.Problems.MaxwellFiveEqualCharges.Statement

namespace MathProver.Problems.MaxwellFiveEqualCharges
open Metric
open scoped NNReal

/-- A derivative enclosure and a center residual suffice to enclose a fixed point.
Using the product supremum norm makes a closed ball in ℝ × ℝ a square. -/
theorem fixedPoint_of_derivative_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : E → E) (D : E → E →L[ℝ] E)
    (c : E) {r : ℝ} (hr : 0 ≤ r) (k : ℝ≥0) (hk : k < 1)
    (hf : ∀ x ∈ closedBall c r, HasFDerivAt f (D x) x)
    (hD : ∀ x ∈ closedBall c r, ‖D x‖₊ ≤ k)
    (hc : dist (f c) c + k*r ≤ r) :
    ∃ x ∈ closedBall c r, f x = x := by
  have hl : LipschitzOnWith k f (closedBall c r) :=
    (convex_closedBall c r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => (hf x hx).hasFDerivWithinAt) hD
  have hcenter := mem_closedBall_self (x := c) hr
  have hm : Set.MapsTo f (closedBall c r) (closedBall c r) := by
    intro x hx
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hl x hx c hcenter
    exact (dist_triangle (f x) (f c) c).trans (by
      have h := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) k.coe_nonneg
      linarith)
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm ⟨hk, hl.mapsToRestrict hm⟩ hcenter (edist_ne_top _ _)
  exact ⟨x, hx, hfix⟩

end MathProver.Problems.MaxwellFiveEqualCharges
