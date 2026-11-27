import MathProver.Problems.MaxwellFiveEqualCharges.FiveUnique
import MathProver.Problems.MaxwellFiveEqualCharges.MirrorOrbit
import MathProver.Problems.MaxwellFiveEqualCharges.LowerBound

namespace MathProver.Problems.MaxwellFiveEqualCharges
open RectangleCover
noncomputable section

private theorem orbit_le_six (x z : ℝ) : (mirrorOrbit x z).card ≤ 6 := by
  classical
  have three (p : Space) : (spins p).card ≤ 3 := Finset.card_le_three
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (three _) (three _))

private theorem rotate_axial (z : ℝ) : rotate (mirror 0 z) = mirror 0 z := by
  ext k; fin_cases k <;> simp [rotate,mirror]

private theorem orbit_le_two (z : ℝ) : (mirrorOrbit 0 z).card ≤ 2 := by
  classical
  have one (t : ℝ) : (spins (mirror 0 t)).card = 1 := by simp [spins,rotate_axial]
  simpa [mirrorOrbit,one] using Finset.card_union_le (spins (mirror 0 z)) (spins (mirror 0 (-z)))

private theorem orbit_le_three (x : ℝ) : (mirrorOrbit x 0).card ≤ 3 := by
  simp only [mirrorOrbit, neg_zero, Finset.union_self]
  exact Finset.card_le_three

private theorem upper_of_roots {z x : ℝ} {u v : Plane}
    (rep : ∀ p ∈ equilibria q a, p ∈ mirrorOrbit 0 0 ∨ p ∈ mirrorOrbit 0 z ∨
      p ∈ mirrorOrbit x 0 ∨ p ∈ mirrorOrbit u.1 u.2 ∨ p ∈ mirrorOrbit v.1 v.2) :
    (equilibria q a).encard ≤ 18 := by
  classical
  let S := mirrorOrbit 0 0 ∪ (mirrorOrbit 0 z ∪ (mirrorOrbit x 0 ∪
    (mirrorOrbit u.1 u.2 ∪ mirrorOrbit v.1 v.2)))
  have sub : equilibria q a ⊆ (↑S : Set Space) := by
    intro p hp
    simpa only [S, Finset.mem_coe, Finset.mem_union] using rep p hp
  have h0 : (mirrorOrbit 0 0).card = 1 := by simp [mirrorOrbit,spins,rotate_axial]
  have hc : S.card ≤ 18 := by
    dsimp [S]
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (Finset.card_union_le _ _) _) _) _
      _ ≤ 18 := by grind [orbit_le_two z, orbit_le_three x, orbit_le_six u.1 u.2, orbit_le_six v.1 v.2]
  have eq := Set.encard_mono sub
  simpa using eq.trans (show (↑S : Set Space).encard ≤ 18 by simpa using (show (S.card : ℕ∞) ≤ (18 : ℕ) by exact_mod_cast hc))

/-- The only global numerical input is localization to a root square on the
upper mirror. Individual witness theorems locate the five representatives. -/
theorem claim_of_mirror_cover
    (cover : ∀ {x z : ℝ}, x ∈ Set.Icc (-(1/2)) 1 → z ∈ Set.Icc 0 (9/8) →
      mirror x z ∈ equilibria q a → ∃ i, (rootSquare i).Contains x z) : Claim := by
  obtain ⟨z,hz,ez⟩ := positive_pole
  obtain ⟨x,hx,ex⟩ := nearby_nondegenerate
  obtain ⟨u,hu,eu⟩ := inner_root
  obtain ⟨v,hv,ev⟩ := outer_root
  let f : Fin 5 → Plane := ![(0,0),(0,z),(x,0),u,v]
  have inside (i : Fin 5) : (rootSquare i).Contains (f i).1 (f i).2 := by
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hu hv
    obtain ⟨⟨u1,u2⟩,u3,u4⟩ := hu
    obtain ⟨⟨v1,v2⟩,v3,v4⟩ := hv
    fin_cases i <;> norm_num [rootSquare,Box.Contains,unit,f,Set.mem_Icc] <;>
      dsimp [leftEnd,rightEnd] at * <;>
      (repeat' apply And.intro) <;> linarith [hx.1,hx.2,hz.1,hz.2]
  have roots (i : Fin 5) : mirrorMap (f i) ∈ equilibria q a := by
    fin_cases i
    · have e : mirrorMap (f 0) = 0 := by ext k; fin_cases k <;> rfl
      exact e.symm ▸ origin_nondegenerate.1
    · exact ez.1
    · exact ex.1
    · exact eu.1
    · exact ev.1
  apply claimB_of_upper_bound claimA_verified
  apply upper_of_roots (z := z) (x := x) (u := u) (v := v)
  intro p hp
  obtain ⟨t,ht,w,hw,he,ho⟩ := mirror_orbit_representative hp
  obtain ⟨i,hi⟩ := cover ht hw he
  have eqn := rootSquare_unique i (p := (t,w)) hi (inside i) he (roots i)
  have mem : p ∈ mirrorOrbit (f i).1 (f i).2 := by rw [← eqn]; exact ho
  fin_cases i <;> simp [f] at mem <;> tauto

end
end MathProver.Problems.MaxwellFiveEqualCharges
