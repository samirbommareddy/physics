import MathProver.Problems.MaxwellFiveEqualCharges.Statement

namespace MathProver.Problems.MaxwellFiveEqualCharges
open scoped Topology Gradient RealInnerProductSpace
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem distance_derivative (x b : Space) (h : x ≠ b) :
    HasFDerivAt (fun y => dist y b) (‖x-b‖⁻¹ • innerSL ℝ (x-b)) x := by
  have hn : ‖x-b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hd := ((hasFDerivAt_id x).sub_const b).norm_sq
  have hs := hd.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at hs
  convert hs using 1
  · simp [dist_eq_norm]
  · ext v
    simp
    field_simp

theorem inverse_distance_derivative (x b : Space) (h : x ≠ b) :
    HasFDerivAt (fun y => (dist y b)⁻¹) ((-(dist x b)⁻¹ ^ 3) • innerSL ℝ (x-b)) x := by
  have hd := (hasDerivAt_inv (dist_ne_zero.mpr h)).comp_hasFDerivAt x (distance_derivative x b h)
  change HasFDerivAt _ _ _ at hd
  rw [smul_smul, ← dist_eq_norm] at hd
  convert hd using 1 <;> congr 1; ring

theorem unit_potential_derivative {n : ℕ} (b : Fin n → Space) (x : Space)
    (h : x ∉ Set.range b) :
    HasFDerivAt (potential (fun _ => 1) b)
      (∑ j, (-(dist x (b j))⁻¹ ^ 3) • innerSL ℝ (x-b j)) x := by
  change HasFDerivAt (fun y => ∑ j, 1 / dist y (b j)) _ x
  simpa only [one_div] using HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => inverse_distance_derivative x (b j) (fun e => h ⟨j, e.symm⟩))

theorem unit_hessian {n : ℕ} (b : Fin n → Space) (x v w : Space)
    (h : x ∉ Set.range b) :
    iteratedFDeriv ℝ 2 (potential (fun _ => 1) b) x ![v,w] =
      ∑ j, (3 * (dist x (b j))⁻¹ ^ 5 * ⟪x-b j,v⟫ * ⟪x-b j,w⟫ -
        (dist x (b j))⁻¹ ^ 3 * ⟪v,w⟫) := by
  have hi (j : Fin n) := inverse_distance_derivative x (b j) (fun e => h ⟨j,e.symm⟩)
  have hd (j : Fin n) := (((hi j).pow 3).neg).smul
    ((innerSL ℝ (E := Space)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (b j)))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  have he : fderiv ℝ (potential (fun _ => 1) b) =ᶠ[𝓝 x]
      (fun y => ∑ j, (-(dist y (b j))⁻¹ ^ 3) • innerSL ℝ (y-b j)) := by
    filter_upwards [(Set.finite_range b).isClosed.isOpen_compl.mem_nhds h] with y hy
    exact (unit_potential_derivative b y hy).fderiv
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he.fderiv_eq]
  erw [hs.fderiv]
  simp [-Finset.sum_sub_distrib, innerSL_apply_apply, inner_sub_left]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← inv_pow]
  ring_nf
  rfl

theorem origin_equilibrium : (0 : Space) ∈ equilibria q a := by
  have hh (i : Fin 5) : ‖a i‖ = (if i.val < 3 then 1 else 9/8) := by
    fin_cases i <;> simp [a, EuclideanSpace.norm_eq, Fin.sum_univ_three, div_pow] <;> norm_num
  have hn : (0 : Space) ∉ Set.range a := by
    rintro ⟨i, hi⟩
    have := hh i
    rw [hi, norm_zero] at this
    split at this <;> norm_num at this
  refine ⟨hn, ?_⟩
  change gradient (potential (fun _ => 1) a) 0 = 0
  simp only [gradient, (unit_potential_derivative a 0 hn).fderiv]
  suffices hz : (∑ j, (-(dist (0 : Space) (a j))⁻¹ ^ 3) • innerSL ℝ (0-a j)) = 0 by rw [hz]; simp
  ext v
  simp only [dist_zero_left, hh]
  simp [Fin.sum_univ_succ, a, PiLp.inner_apply]
  ring

end MathProver.Problems.MaxwellFiveEqualCharges
