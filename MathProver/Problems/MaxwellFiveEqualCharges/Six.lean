import MathProver.Problems.MaxwellFiveEqualCharges.PolarAxis
import MathProver.Problems.MaxwellFiveEqualCharges.Symmetry

namespace MathProver.Problems.MaxwellFiveEqualCharges

theorem six_low : 6 ≤ (nondegenerateEquilibria q a ∩ {x : Space | |x 2| ≤ 0.15}).encard := by
  obtain ⟨z, hz, hp⟩ := positive_pole
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.14606) hz.1
  let E := nondegenerateEquilibria q a ∩ {x : Space | x 2 = 0}
  let p := pole z
  let m := reflectZ p
  have hm : m ∉ E := fun h => (neg_ne_zero.mpr hz0.ne') h.2
  have hpE : p ∉ E := fun h => hz0.ne' h.2
  have hpm : p ≠ m := by
    intro h
    have e := congrArg (fun x : Space => x 2) h
    change z = -z at e
    linarith
  have hsub : insert p (insert m E) ⊆ nondegenerateEquilibria q a ∩ {x : Space | |x 2| ≤ 0.15} := by
    have hz15 : |z| ≤ 0.15 := by rw [abs_of_pos hz0]; linarith [hz.2]
    refine Set.insert_subset ?_ ?_
    · exact ⟨hp,hz15⟩
    refine Set.insert_subset ?_ ?_
    · exact ⟨reflectZ_mem hp, show |-z| ≤ 0.15 by simpa using hz15⟩
    intro x hx
    exact ⟨hx.1, by change |x 2| ≤ 0.15; rw [hx.2]; norm_num⟩
  have h := Set.encard_le_encard hsub
  rw [Set.encard_insert_of_notMem (by simpa only [Set.mem_insert_iff, not_or] using And.intro hpm hpE),
    Set.encard_insert_of_notMem hm] at h
  calc
    6 = (4 : ℕ∞) + 1 + 1 := by norm_num
    _ ≤ E.encard + 1 + 1 := add_le_add_left (add_le_add_left four_equatorial 1) 1
    _ ≤ _ := h

theorem six_nondegenerate : 6 ≤ (nondegenerateEquilibria q a).encard :=
  six_low.trans (Set.encard_le_encard Set.inter_subset_left)

end MathProver.Problems.MaxwellFiveEqualCharges
