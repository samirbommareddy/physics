import MathProver.Problems.MaxwellFiveEqualCharges.Subdivision
import MathProver.Problems.MaxwellFiveEqualCharges.SiteExclusion
import MathProver.Problems.MaxwellFiveEqualCharges.Mirror

namespace MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover

def rootSquare : Fin 5 → Box :=
  ![⟨-17592186044416,17592186044416,-17592186044416,17592186044416⟩,
    ⟨-17592186044416,17592186044416,10507437741113903,10542622113202735⟩,
    ⟨-1251201622727114,-1216017250638282,-17592186044416,17592186044416⟩,
    ⟨3090428457974402,3125612830063234,11200227408541028,11235411780629860⟩,
    ⟨12477370440661740,12512554812750572,19415891070425169,19451075442514001⟩]

def Box.inside (b c : Box) : Bool :=
  c.xl ≤ b.xl && b.xu ≤ c.xu && c.zl ≤ b.zl && b.zu ≤ c.zu

private theorem unit_mono : Monotone unit := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem Box.contains_of_inside {b c : Box} (hi : b.inside c) {x z : ℝ}
    (hp : b.Contains x z) : c.Contains x z := by
  simp [Box.inside] at hi
  exact ⟨⟨(unit_mono hi.1.1.1).trans hp.1.1, hp.1.2.trans (unit_mono hi.1.1.2)⟩,
    ⟨(unit_mono hi.1.2).trans hp.2.1, hp.2.2.trans (unit_mono hi.2)⟩⟩

private def poleCell : Box := ⟨-(2^53), 2^52, 63*2^50, 9*2^53⟩
private def vertexCell : Box := ⟨13*2^52, 2^56, 0, 9*2^50⟩

private def specialOK (cell : Reason × Box) : Bool :=
  match cell.1 with
  | .root j => cell.2.inside (rootSquare j)
  | .site j => (j == 0 && cell.2.inside vertexCell) || (j == 3 && cell.2.inside poleCell)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem all_special : (subdivision.cells upperMirror).all specialOK = true := by
  decide +kernel

theorem root_cell_subset {b : Box} {i : Fin 5} (hb : (.root i, b) ∈ subdivision.cells upperMirror)
    {x z : ℝ} (hp : b.Contains x z) : (rootSquare i).Contains x z :=
  Box.contains_of_inside (List.all_eq_true.mp all_special _ hb) hp

theorem site_cell_excludes {b : Box} {i : Fin 5} (hb : (.site i, b) ∈ subdivision.cells upperMirror)
    {x z : ℝ} (hp : b.Contains x z) : mirror x z ∉ equilibria q a := by
  intro he
  have chk := List.all_eq_true.mp all_special _ hb
  simp [specialOK] at chk
  rcases chk with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  all_goals
    obtain ⟨hx,hz⟩ := Box.contains_of_inside hi hp
    norm_num [Set.mem_Icc, vertexCell, poleCell, unit] at hx hz
  · have d := equilibrium_site_clearance he 0
    have ds : dist (mirror x z) (a 0) ^ 2 = (x-1)^2 + z^2 := by
      rw [EuclideanSpace.dist_sq_eq]
      norm_num [mirror, a, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    have bound : (x-1)^2 + z^2 ≤ 1/16 := by
      have h0 : (x-1)^2 ≤ (3/16 : ℝ)^2 := sq_le_sq' (by linarith [hx.1, hz.1]) (by linarith [hx.2,hz.2])
      have h1 : (z)^2 ≤ (9/64 : ℝ)^2 := sq_le_sq' (by linarith [hx.1, hz.1]) (by linarith [hx.2,hz.2])
      linarith
    nlinarith [mul_pos (sub_pos.mpr d) (show 0 < dist (mirror x z) (a 0) + 1/4 by positivity)]
  · have d := equilibrium_site_clearance he 3
    have ds : dist (mirror x z) (a 3) ^ 2 = x^2 + (z-9/8)^2 := by
      rw [EuclideanSpace.dist_sq_eq]
      norm_num [mirror, a, Fin.sum_univ_three, Real.dist_eq, sq_abs]
    have bound : x^2 + (z-9/8)^2 ≤ 1/16 := by
      have h0 : (x)^2 ≤ (1/8 : ℝ)^2 := sq_le_sq' (by linarith [hx.1, hz.1]) (by linarith [hx.2,hz.2])
      have h1 : (z-9/8)^2 ≤ (9/64 : ℝ)^2 := sq_le_sq' (by linarith [hx.1, hz.1]) (by linarith [hx.2,hz.2])
      linarith
    nlinarith [mul_pos (sub_pos.mpr d) (show 0 < dist (mirror x z) (a 3) + 1/4 by positivity)]

end MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
