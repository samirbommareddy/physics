import MathProver.Problems.MaxwellFiveEqualCharges.Contraction
import MathProver.Problems.MaxwellFiveEqualCharges.MirrorBounds
import MathProver.Problems.MaxwellFiveEqualCharges.MirrorDerivative

namespace MathProver.Problems.MaxwellFiveEqualCharges
open Metric
open scoped NNReal
noncomputable section

private theorem row_bound (a b u v m : ℝ) (ha : a ∈ Set.Icc (-0.01) 0.01)
    (hb : b ∈ Set.Icc (-0.01) 0.01) (hu : |u| ≤ m) (hv : |v| ≤ m) :
    |a*u+b*v| ≤ 0.02*m := by
  have A : |a| ≤ 0.01 := abs_le.mpr ha
  have B : |b| ≤ 0.01 := abs_le.mpr hb
  calc
    _ ≤ |a*u|+|b*v| := abs_add_le _ _
    _ ≤ 0.01*m+0.01*m := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul A hu (abs_nonneg _) (by norm_num))
        (mul_le_mul B hv (abs_nonneg _) (by norm_num))
    _ = _ := by ring

private theorem root_in_box (c : Plane) (a' b d : ℝ)
    (hinv : a'*d-b^2 ≠ 0)
    (hs : ∀ p ∈ closedBall c 0.000001, mirrorMap p ∉ Set.range a)
    (hb : ∀ p ∈ closedBall c 0.000001, JacobianBox p.1 p.2 a' b d)
    (hc : ResidualBox c.1 c.2 a' b d) :
    ∃ p ∈ closedBall c 0.000001, mirror p.1 p.2 ∈ nondegenerateEquilibria q a := by
  let M := planeMatrix a' b b d
  let f (p : Plane) := p - M (restrictedField p)
  let H (p : Plane) := planeMatrix (mirrorXX p.1 p.2) (mirrorXZ p.1 p.2)
    (mirrorXZ p.1 p.2) (mirrorZZ p.1 p.2)
  let D (p : Plane) := ContinuousLinearMap.id ℝ Plane - M.comp (H p)
  have df (p : Plane) (hp : p ∈ closedBall c 0.000001) : HasFDerivAt f (D p) p :=
    (hasFDerivAt_id p).sub (M.hasFDerivAt.comp p (restrictedField_derivative p (hs p hp)))
  have bound (p : Plane) (hp : p ∈ closedBall c 0.000001) : ‖D p‖₊ ≤ (0.02 : ℝ≥0) := by
    change ‖D p‖ ≤ (0.02 : ℝ)
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    obtain ⟨h1,h2,h3,h4,_,_⟩ := hb p hp
    have negI {u : ℝ} (h : u ∈ Set.Icc (-0.01) 0.01) : -u ∈ Set.Icc (-0.01) 0.01 :=
      ⟨by linarith [h.2], by linarith [h.1]⟩
    have eqn : D p v =
        ((1-(a'*mirrorXX p.1 p.2+b*mirrorXZ p.1 p.2))*v.1 -
          (a'*mirrorXZ p.1 p.2+b*mirrorZZ p.1 p.2)*v.2,
        -(b*mirrorXX p.1 p.2+d*mirrorXZ p.1 p.2)*v.1 +
          (1-(b*mirrorXZ p.1 p.2+d*mirrorZZ p.1 p.2))*v.2) := by
      ext <;> simp [D, H, M] <;> ring
    rw [eqn, Prod.norm_def, max_le_iff]
    have hu : |v.1| ≤ ‖v‖ := le_max_left _ _
    have hv : |v.2| ≤ ‖v‖ := le_max_right _ _
    exact ⟨by simpa only [Real.norm_eq_abs, sub_eq_add_neg, neg_mul] using row_bound _ _ _ _ _ h1 (negI h2) hu hv,
      row_bound _ _ _ _ _ (negI h3) h4 hu hv⟩
  have hcc : c ∈ closedBall c 0.000001 := mem_closedBall_self (by norm_num)
  have residual : dist (f c) c ≤ 0.0000001 := by
    rw [Prod.dist_eq, max_le_iff]
    obtain ⟨h1,h2⟩ := hc
    simpa [f,M, restrictedField_eq _ (hs c hcc), Real.dist_eq, abs_le] using
      (show |a'*mirrorGx c.1 c.2+b*mirrorGz c.1 c.2| ≤ 0.0000001 ∧
        |b*mirrorGx c.1 c.2+d*mirrorGz c.1 c.2| ≤ 0.0000001 from
        ⟨abs_le.mpr h1, abs_le.mpr h2⟩)
  obtain ⟨p,hp,he⟩ := fixedPoint_of_derivative_box f D c (by norm_num : (0:ℝ) ≤ 0.000001)
    0.02 (by norm_num) df bound (by norm_num; linarith)
  have zeroM : M (restrictedField p) = 0 := by
    apply (sub_eq_self.mp he)
  have ex := congrArg Prod.fst zeroM
  have ez := congrArg Prod.snd zeroM
  simp [M, restrictedField_eq p (hs p hp)] at ex ez
  have gx : mirrorGx p.1 p.2 = 0 := (mul_eq_zero.mp (show
    (a'*d-b^2)*mirrorGx p.1 p.2 = 0 by linear_combination d*ex-b*ez)).resolve_left hinv
  have gz : mirrorGz p.1 p.2 = 0 := (mul_eq_zero.mp (show
    (a'*d-b^2)*mirrorGz p.1 p.2 = 0 by linear_combination a'*ez-b*ex)).resolve_left hinv
  obtain ⟨_,_,_,_,hy,hd⟩ := hb p hp
  exact ⟨p,hp,mirror_mem _ _ (hs p hp) gx gz hy.ne hd⟩

private theorem coords {c p : Plane} (h : p ∈ closedBall c 0.000001) :
    p.1 ∈ Set.Icc (c.1-0.000001) (c.1+0.000001) ∧
    p.2 ∈ Set.Icc (c.2-0.000001) (c.2+0.000001) := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at h
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

private theorem siteFree (p : Plane) (hx : 0 < p.1) (hz : 0 < p.2) :
    mirrorMap p ∉ Set.range a := by
  rintro ⟨j,h⟩
  have h0 := congrArg (fun v : Space => v 0) h
  have h2 := congrArg (fun v : Space => v 2) h
  change (a j) 0 = p.1 at h0
  change (a j) 2 = p.2 at h2
  fin_cases j <;> norm_num [a] at h0 h2 <;> linarith

theorem inner_root : ∃ p ∈ closedBall ((0.043132451,0.155678520) : Plane) 0.000001,
    mirror p.1 p.2 ∈ nondegenerateEquilibria q a := by
  apply root_in_box _ 6.548 2.880 3.575 (by norm_num)
  · intro p hp
    obtain ⟨hx,hz⟩ := coords hp
    exact siteFree _ (by norm_num at hx; linarith [hx.1]) (by norm_num at hz; linarith [hz.1])
  · intro p hp
    obtain ⟨hx,hz⟩ := coords hp
    exact inner_JacobianBox _ _ (by norm_num at hx ⊢; exact hx) (by norm_num at hz ⊢; exact hz)
  · apply inner_ResidualBox <;> constructor <;> norm_num

theorem outer_root : ∃ p ∈ closedBall ((0.173402440,0.269693757) : Plane) 0.000001,
    mirror p.1 p.2 ∈ nondegenerateEquilibria q a := by
  apply root_in_box _ (-1.423) (-1.639) (-1.120) (by norm_num)
  · intro p hp
    obtain ⟨hx,hz⟩ := coords hp
    exact siteFree _ (by norm_num at hx; linarith [hx.1]) (by norm_num at hz; linarith [hz.1])
  · intro p hp
    obtain ⟨hx,hz⟩ := coords hp
    exact outer_JacobianBox _ _ (by norm_num at hx ⊢; exact hx) (by norm_num at hz ⊢; exact hz)
  · apply outer_ResidualBox <;> constructor <;> norm_num

end
end MathProver.Problems.MaxwellFiveEqualCharges
