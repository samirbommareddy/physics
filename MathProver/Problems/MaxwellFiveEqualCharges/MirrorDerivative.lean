import MathProver.Problems.MaxwellFiveEqualCharges.Mirror

namespace MathProver.Problems.MaxwellFiveEqualCharges
noncomputable section
abbrev Plane := ℝ × ℝ

def mirrorMap : Plane →L[ℝ] Space := LinearMap.toContinuousLinearMap {
  toFun := fun p => mirror p.1 p.2
  map_add' := by intro x y; ext i; fin_cases i <;> simp [mirror]
  map_smul' := by intro c x; ext i; fin_cases i <;> simp [mirror] }

def planeMatrix (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem planeMatrix_apply (a b c d : ℝ) (p : Plane) :
    planeMatrix a b c d p = (a*p.1+b*p.2, c*p.1+d*p.2) := rfl

private def readField : (Space →L[ℝ] ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1 : Space)).prod
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 2 1 : Space))

def restrictedField (p : Plane) := readField (fderiv ℝ (potential q a) (mirrorMap p))

theorem restrictedField_eq (p : Plane) (hs : mirrorMap p ∉ Set.range a) :
    restrictedField p = (mirrorGx p.1 p.2, mirrorGz p.1 p.2) := by
  apply Prod.ext <;> change fderiv ℝ (potential q a) (mirror p.1 p.2) _ = _
  all_goals rw [mirror_field _ _ hs]; simp

private theorem smooth_potential (x : Space) (hs : x ∉ Set.range a) :
    ContDiffAt ℝ 2 (potential q a) x := by
  apply ContDiffAt.sum
  intro j _
  have hn : x-a j ≠ 0 := sub_ne_zero.mpr (fun h => hs ⟨j,h.symm⟩)
  exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ hn)
    (norm_ne_zero_iff.mpr hn)

theorem restrictedField_derivative (p : Plane) (hs : mirrorMap p ∉ Set.range a) :
    HasFDerivAt restrictedField
      (planeMatrix (mirrorXX p.1 p.2) (mirrorXZ p.1 p.2)
        (mirrorXZ p.1 p.2) (mirrorZZ p.1 p.2)) p := by
  have hd := ((smooth_potential _ hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)
  have h := readField.hasFDerivAt.comp p (hd.hasFDerivAt.comp p mirrorMap.hasFDerivAt)
  suffices e : planeMatrix (mirrorXX p.1 p.2) (mirrorXZ p.1 p.2) (mirrorXZ p.1 p.2) (mirrorZZ p.1 p.2) =
      readField.comp ((fderiv ℝ (fderiv ℝ (potential q a)) (mirrorMap p)).comp mirrorMap) by rwa [e]

  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · change _ = fderiv ℝ (fderiv ℝ (potential q a)) (mirror p.1 p.2)
      (mirror v.1 v.2) (EuclideanSpace.single 0 1)
    have e := mirror_hessian p.1 p.2 hs (mirror v.1 v.2) (EuclideanSpace.single 0 1)
    rw [iteratedFDeriv_two_apply] at e
    simpa [mirror, add_comm] using e.symm
  · change _ = fderiv ℝ (fderiv ℝ (potential q a)) (mirror p.1 p.2)
      (mirror v.1 v.2) (EuclideanSpace.single 2 1)
    have e := mirror_hessian p.1 p.2 hs (mirror v.1 v.2) (EuclideanSpace.single 2 1)
    rw [iteratedFDeriv_two_apply] at e
    simpa [mirror, add_comm] using e.symm

end
end MathProver.Problems.MaxwellFiveEqualCharges
