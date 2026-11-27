import MathProver.Problems.MaxwellFiveEqualCharges.Localization
import MathProver.Problems.MaxwellFiveEqualCharges.Symmetry
import MathProver.Problems.MaxwellFiveEqualCharges.Mirror

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section

def spins (p : Space) : Finset Space := by
  classical
  exact {p, rotate p, rotate (rotate p)}

def mirrorOrbit (x z : ℝ) := (spins (mirror x z)) ∪ (spins (mirror x (-z)))

private theorem rotate_three (p : Space) : rotate (rotate (rotate p)) = p := by
  have cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  ext k
  fin_cases k <;> simp [rotate] <;> ring_nf <;> norm_num [cube] <;> ring

private theorem bisector_y {p : Space} (h : dist p (a 1) = dist p (a 2)) : p 1 = 0 := by
  have h' := congrArg (fun d : ℝ => d^2) h
  simp only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, Fin.sum_univ_three] at h'
  norm_num [a] at h'
  have zero : p 1 * Real.sqrt 3 = 0 := by nlinarith
  exact (mul_eq_zero.mp zero).resolve_right (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem cycle_dist (p : Space) (i j : Fin 5) (h : dist p (a i) = dist p (a j)) :
    dist (rotate p) (a (rotationPerm i)) = dist (rotate p) (a (rotationPerm j)) := by
  rwa [← (rotation_permutes_charges i).1, ← (rotation_permutes_charges j).1, rotate_dist, rotate_dist]

private theorem rotate_to_mirror {p : Space} (hp : p ∈ equilibria q a) :
    ∃ t ∈ equilibria q a, t 1 = 0 ∧ p ∈ spins t := by
  classical
  rcases equilibrium_on_bisector hp with h | h | h
  · have d : dist (rotate p) (a 1) = dist (rotate p) (a 2) := cycle_dist p 0 1 h
    exact ⟨_,rotate_equilibrium hp,bisector_y d,by simp [spins,rotate_three]⟩
  · exact ⟨_,hp,bisector_y h,by simp [spins]⟩
  · have d : dist (rotate p) (a 0) = dist (rotate p) (a 1) := cycle_dist p 2 0 h
    have e : dist (rotate (rotate p)) (a 1) = dist (rotate (rotate p)) (a 2) :=
      cycle_dist _ 0 1 d
    exact ⟨_,rotate_equilibrium (rotate_equilibrium hp),bisector_y e,by simp [spins,rotate_three]⟩

theorem mirror_orbit_representative {p : Space} (hp : p ∈ equilibria q a) :
    ∃ x ∈ Set.Icc (-(1/2)) 1, ∃ z ∈ Set.Icc 0 (9/8),
      mirror x z ∈ equilibria q a ∧ p ∈ mirrorOrbit x z := by
  obtain ⟨t,ht,hy,hm⟩ := rotate_to_mirror hp
  obtain ⟨hx,hz⟩ := equilibrium_mirror_rectangle ht
  have eqn : t = mirror (t 0) (t 2) := by
    ext k
    fin_cases k <;> simp [mirror,hy]
  rcases le_total 0 (t 2) with h | h
  · exact ⟨_,hx,_,⟨h,hz.2⟩,eqn ▸ ht, Finset.mem_union_left _ (eqn ▸ hm)⟩
  · have e : reflectZ t = mirror (t 0) (-(t 2)) := by
      ext k; fin_cases k <;> simp [reflectZ,mirror,hy]
    refine ⟨_,hx,_,⟨by linarith, by linarith [hz.1]⟩, e ▸ reflect_equilibrium ht, ?_⟩
    apply Finset.mem_union_right
    simpa only [neg_neg, ← eqn] using hm

end
end MathProver.Problems.MaxwellFiveEqualCharges
