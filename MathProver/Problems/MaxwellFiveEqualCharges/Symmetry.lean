import MathProver.Problems.MaxwellFiveEqualCharges.Certificate

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Gradient RealInnerProductSpace
noncomputable section

private def rotLinear : Space →ₗ[ℝ] Space where
  toFun := rotate
  map_add' x y := by ext i; fin_cases i <;> simp [rotate] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [rotate] <;> ring

private def flipLinear : Space →ₗ[ℝ] Space where
  toFun := reflectZ
  map_add' x y := by ext i; fin_cases i <;> simp [reflectZ, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [reflectZ]

private def rotIso : Space ≃ₗᵢ[ℝ] Space :=
  (rotLinear.isometryOfInner (by
    intro x y
    simp [rotLinear, rotate, PiLp.inner_apply, Fin.sum_univ_three]
    ring_nf
    norm_num
    ring)).toLinearIsometryEquiv rfl

private def flipIso : Space ≃ₗᵢ[ℝ] Space :=
  (flipLinear.isometryOfInner (by
    intro x y
    simp [flipLinear, reflectZ, PiLp.inner_apply, Fin.sum_univ_three])).toLinearIsometryEquiv rfl

theorem symmetry_equilibrium (T : Space ≃ₗᵢ[ℝ] Space) (σ : Equiv.Perm (Fin 5))
    (ha : ∀ j, T (a j) = a (σ j)) {x : Space} (hx : x ∈ equilibria q a) :
    T x ∈ equilibria q a := by
  obtain ⟨hs, hg⟩ := hx
  have hs' : T x ∉ Set.range a := by
    rintro ⟨j, hj⟩
    exact hs ⟨σ.symm j, T.injective (by simpa [ha] using hj)⟩
  have hd (v : Space) : fderiv ℝ (potential q a) (T x) (T v) =
      fderiv ℝ (potential q a) x v := by
    unfold q
    rw [(unit_potential_derivative a _ hs').fderiv, (unit_potential_derivative a _ hs).fderiv]
    simp only [sum_apply, smul_apply, innerSL_apply_apply]
    rw [← Equiv.sum_comp σ]
    simp only [← ha, ← map_sub, T.dist_map, T.inner_map_map]
  refine ⟨hs', ?_⟩
  have hz : fderiv ℝ (potential q a) x = 0 := by rw [← toDual_gradient, hg, map_zero]
  have hz' : fderiv ℝ (potential q a) (T x) = 0 := by
    ext u
    obtain ⟨v, rfl⟩ := T.surjective u
    simp [hd, hz]
  simp [gradient, hz']

theorem symmetry_mem (T : Space ≃ₗᵢ[ℝ] Space) (σ : Equiv.Perm (Fin 5))
    (ha : ∀ j, T (a j) = a (σ j)) {x : Space} (hx : x ∈ nondegenerateEquilibria q a) :
    T x ∈ nondegenerateEquilibria q a := by
  have he := symmetry_equilibrium T σ ha hx.1
  obtain ⟨⟨hs, _⟩, hn⟩ := hx
  have hs' := he.1
  have hh (v w : Space) : iteratedFDeriv ℝ 2 (potential q a) (T x) ![T v,T w] =
      iteratedFDeriv ℝ 2 (potential q a) x ![v,w] := by
    unfold q
    rw [unit_hessian a _ _ _ hs', unit_hessian a _ _ _ hs, ← Equiv.sum_comp σ]
    simp only [← ha, ← map_sub, T.dist_map, T.inner_map_map]
  refine ⟨he, ?_⟩
  intro u hu
  obtain ⟨v, rfl⟩ := T.surjective u
  obtain ⟨w, hw⟩ := hn v (fun hv => hu (by simp [hv]))
  exact ⟨T w, by rwa [hh]⟩

theorem rotate_dist (p u : Space) : dist (rotate p) (rotate u) = dist p u := rotIso.dist_map p u

theorem rotate_equilibrium {p : Space} (hp : p ∈ equilibria q a) : rotate p ∈ equilibria q a :=
  symmetry_equilibrium rotIso rotationPerm (fun j => (rotation_permutes_charges j).1) hp

theorem reflect_equilibrium {p : Space} (hp : p ∈ equilibria q a) : reflectZ p ∈ equilibria q a :=
  symmetry_equilibrium flipIso (Equiv.swap 3 4) (fun j => (reflection_permutes_charges j).1) hp

theorem rotate_mem {x : Space} (hx : x ∈ nondegenerateEquilibria q a) :
    rotate x ∈ nondegenerateEquilibria q a :=
  symmetry_mem rotIso rotationPerm (fun j => (rotation_permutes_charges j).1) hx

theorem reflectZ_mem {x : Space} (hx : x ∈ nondegenerateEquilibria q a) :
    reflectZ x ∈ nondegenerateEquilibria q a :=
  symmetry_mem flipIso (Equiv.swap 3 4) (fun j => (reflection_permutes_charges j).1) hx

/-- Origin and the three distinct rotations of the equatorial root. -/
theorem four_equatorial : 4 ≤ (nondegenerateEquilibria q a ∩ {x : Space | x 2 = 0}).encard := by
  classical
  obtain ⟨t, ht, he⟩ := nearby_nondegenerate
  have ht0 : t < 0 := ht.2.trans_lt (by norm_num [rightEnd])
  let p := axis t
  let r := rotate p
  let s := rotate r
  have hp : p 0 < 0 := by simpa [p, axis] using ht0
  have hr : 0 < r 0 := by simp [r, p, rotate, axis, ht0]
  have hr' : r 1 < 0 := by simp [r, p, rotate, axis]; nlinarith [mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)) ht0]
  have hs' : 0 < s 1 := by
    simp [s, r, p, rotate, axis]
    nlinarith [mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)) ht0]
  have hs : 0 < s 0 := by
    simp [s, r, p, rotate, axis]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
        (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)) ht0)]
  have hpr : p ≠ r := fun h => (by rw [h] at hp; linarith)
  have hps : p ≠ s := fun h => (by rw [h] at hp; linarith)
  have hrs : r ≠ s := fun h => (by rw [h] at hr'; linarith)
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  let pts : Finset Space := {p,r,s,0}
  have hcard : pts.card = 4 := by simp [pts, hpr, hps, hrs, hp0, hr0, hs0]
  have hsub : (↑pts : Set Space) ⊆ nondegenerateEquilibria q a ∩ {x : Space | x 2 = 0} := by
    intro x hx
    simp only [pts, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨he, rfl⟩, ⟨rotate_mem he, rfl⟩, ⟨rotate_mem (rotate_mem he), rfl⟩,
      ⟨origin_nondegenerate, rfl⟩]
  simpa [hcard] using Set.encard_le_encard hsub

end
end MathProver.Problems.MaxwellFiveEqualCharges
