import MathProver.Problems.MaxwellFiveEqualCharges.FieldCertificate
import MathProver.Problems.MaxwellFiveEqualCharges.SpecialCells

namespace MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
open IntervalField

theorem mirror_square_cover {x z : ℝ} (hx : x ∈ Set.Icc (-(1/2)) 1)
    (hz : z ∈ Set.Icc 0 (9/8)) (he : mirror x z ∈ equilibria q a) :
    ∃ i, (rootSquare i).Contains x z := by
  obtain ⟨⟨r,b⟩,hmem,hp⟩ := subdivision_covers hx hz
  have checked := List.all_eq_true.mp all_field_cells _ hmem
  cases r with
  | root i => exact ⟨i, root_cell_subset hmem hp⟩
  | site i => exact False.elim (site_cell_excludes hmem hp he)
  | field j => exact False.elim (direct_cell_excludes hp checked he)
  | centered j =>
    obtain ⟨hs,hm⟩ := Bool.and_eq_true_iff.mp checked
    exact False.elim (centered_cell_excludes hp (siteFree_sound hs) hm he)

end MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
