import MathProver.Problems.MaxwellFiveEqualCharges.MirrorDerivative

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Gradient
noncomputable section

def mirrorJacobian (p : Plane) := planeMatrix (mirrorXX p.1 p.2) (mirrorXZ p.1 p.2)
  (mirrorXZ p.1 p.2) (mirrorZZ p.1 p.2)

theorem restrictedField_zero {p : Plane} (hp : mirrorMap p ∈ equilibria q a) :
    restrictedField p = 0 := by
  have hd : fderiv ℝ (potential q a) (mirrorMap p) = 0 := by
    rw [← toDual_gradient, hp.2, map_zero]
  simp [restrictedField, hd]

/-- A scalar row of the planar field has an exact centered form on a convex cell.
The intermediate point can differ between the two rows. -/
theorem field_row_mean_value {s : Set Plane} (hs : Convex ℝ s)
    (away : ∀ p ∈ s, mirrorMap p ∉ Set.range a) (row : Plane →L[ℝ] ℝ)
    {c p : Plane} (hc : c ∈ s) (hp : p ∈ s) :
    ∃ t ∈ s, row (restrictedField p) =
      row (restrictedField c) + row (mirrorJacobian t (p - c)) := by
  obtain ⟨t, ht, he⟩ := domain_mvt (f := fun u => row (restrictedField u))
    (f' := fun u => row.comp (mirrorJacobian u))
    (fun u hu => (row.hasFDerivAt.comp u
      (restrictedField_derivative u (away u hu))).hasFDerivWithinAt) hs hc hp
  exact ⟨t, hs.segment_subset hc hp ht, by simpa using (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩

theorem exclude_by_field_row {s : Set Plane} (hs : Convex ℝ s)
    (away : ∀ p ∈ s, mirrorMap p ∉ Set.range a) (row : Plane →L[ℝ] ℝ)
    {c p : Plane} (hc : c ∈ s) (hp : p ∈ s)
    (separated : ∀ t ∈ s, row (restrictedField c) + row (mirrorJacobian t (p-c)) ≠ 0) :
    mirrorMap p ∉ equilibria q a := by
  intro he
  obtain ⟨t, ht, eqn⟩ := field_row_mean_value hs away row hc hp
  exact separated t ht (by rw [← eqn, restrictedField_zero he, map_zero])

/-- A strict derivative bound for the preconditioned map gives uniqueness even
when existence has been proved using a smaller square. -/
theorem unique_of_preconditioned_derivative {s : Set Plane} (hs : Convex ℝ s)
    (away : ∀ p ∈ s, mirrorMap p ∉ Set.range a) (M : Plane →L[ℝ] Plane)
    (k : NNReal) (hk : k < 1)
    (bound : ∀ p ∈ s, ‖ContinuousLinearMap.id ℝ Plane - M.comp (mirrorJacobian p)‖₊ ≤ k)
    {p u : Plane} (hp : p ∈ s) (hu : u ∈ s)
    (ep : mirrorMap p ∈ equilibria q a) (eu : mirrorMap u ∈ equilibria q a) : p = u := by
  let F := fun t : Plane => t - M (restrictedField t)
  have lip : LipschitzOnWith k F s :=
    hs.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun t ht => ((hasFDerivAt_id t).sub
        (M.hasFDerivAt.comp t (restrictedField_derivative t (away t ht)))).hasFDerivWithinAt) bound
  have h := lipschitzOnWith_iff_dist_le_mul.mp lip p hp u hu
  simp [F, restrictedField_zero ep, restrictedField_zero eu] at h
  by_contra ne
  have := mul_lt_mul_of_pos_right (show (k : ℝ) < 1 from hk) (dist_pos.mpr ne)
  linarith

end
end MathProver.Problems.MaxwellFiveEqualCharges
