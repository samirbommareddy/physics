import MathProver.Problems.MaxwellFiveEqualCharges.UniqueBounds
import MathProver.Problems.MaxwellFiveEqualCharges.FieldExclusion

namespace MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover

private theorem square_free (i : Fin 5) (p : Plane) (hp : (rootSquare i).Contains p.1 p.2) :
    mirrorMap p ∉ Set.range a := by
  obtain ⟨hx,hz⟩ := hp
  have small : p.1 < 1/2 ∧ -1/2 < p.2 ∧ p.2 < 1/2 := by
    fin_cases i <;> norm_num [rootSquare,unit,Set.mem_Icc] at hx hz <;>
      exact ⟨by linarith [hx.2], by linarith [hz.1], by linarith [hz.2]⟩
  rintro ⟨j,h⟩
  have ex := congrArg (fun v : Space => v 0) h
  have ey := congrArg (fun v : Space => v 1) h
  have ez := congrArg (fun v : Space => v 2) h
  change a j 0 = p.1 at ex
  change a j 1 = 0 at ey
  change a j 2 = p.2 at ez
  fin_cases j <;> norm_num [a] at ex ez ey <;>
    nlinarith [small.1,small.2.1,small.2.2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem rowNorm {a b : ℝ} (v : Plane) (ha : |a| ≤ 0.25) (hb : |b| ≤ 0.25) :
    |a*v.1 + b*v.2| ≤ (1/2)*‖v‖ := by
  calc
    _ ≤ |a| * |v.1| + |b| * |v.2| := by simpa [abs_mul] using abs_add_le (a*v.1) (b*v.2)
    _ ≤ (0.25)*‖v‖ + (0.25)*‖v‖ := add_le_add
      (mul_le_mul ha (le_max_left _ _) (abs_nonneg _) (by norm_num))
      (mul_le_mul hb (le_max_right _ _) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

private theorem norm_of_entries {p : Plane} {a b d : ℝ} (he : Entries p.1 p.2 a b d) :
    ‖ContinuousLinearMap.id ℝ Plane - (planeMatrix a b b d).comp (mirrorJacobian p)‖₊
      ≤ (1/2 : NNReal) := by
  change ‖_‖ ≤ ((1/2 : NNReal) : ℝ)
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  obtain ⟨ha,hb,hc,hd⟩ := he
  have r1 := rowNorm v ha (show |-(a*mirrorXZ p.1 p.2+b*mirrorZZ p.1 p.2)| ≤ 0.25 by rwa [abs_neg])
  have r2 := rowNorm v (show |-(b*mirrorXX p.1 p.2+d*mirrorXZ p.1 p.2)| ≤ 0.25 by rwa [abs_neg]) hd
  rw [Prod.norm_def, max_le_iff]
  constructor
  · convert r1 using 2
    simp [mirrorJacobian,Real.norm_eq_abs]
    congr 1
    ring
  · convert r2 using 2
    simp [mirrorJacobian,Real.norm_eq_abs]
    congr 1
    ring

/-- At most one equilibrium on each entire closed square of radius 1/4096. -/
theorem rootSquare_unique (i : Fin 5) {p u : Plane}
    (hp : (rootSquare i).Contains p.1 p.2) (hu : (rootSquare i).Contains u.1 u.2)
    (ep : mirrorMap p ∈ equilibria q a) (eu : mirrorMap u ∈ equilibria q a) : p = u := by
  let b := rootSquare i
  let s : Set Plane := Set.Icc (unit b.xl) (unit b.xu) ×ˢ Set.Icc (unit b.zl) (unit b.zu)
  have hs : Convex ℝ s := (convex_Icc _ _).prod (convex_Icc _ _)
  have entries : ∃ a b d : ℝ, ∀ t ∈ s, Entries t.1 t.2 a b d := by
    fin_cases i
    · exact ⟨_,_,_,fun t h => entries0 (x := t.1) (z := t.2) h⟩
    · exact ⟨_,_,_,fun t h => entries1 (x := t.1) (z := t.2) h⟩
    · exact ⟨_,_,_,fun t h => entries2 (x := t.1) (z := t.2) h⟩
    · exact ⟨_,_,_,fun t h => entries3 (x := t.1) (z := t.2) h⟩
    · exact ⟨_,_,_,fun t h => entries4 (x := t.1) (z := t.2) h⟩
  obtain ⟨a,b',d,he⟩ := entries
  exact unique_of_preconditioned_derivative hs (square_free i) (planeMatrix a b' b' d)
    (1/2) (by norm_num) (fun t ht => norm_of_entries (he t ht)) hp hu ep eu

end MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
