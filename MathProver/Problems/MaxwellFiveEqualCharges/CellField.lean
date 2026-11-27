import MathProver.Problems.MaxwellFiveEqualCharges.FieldExpressions
import MathProver.Problems.MaxwellFiveEqualCharges.FieldExclusion
import MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover

namespace MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
open Inclusion Inclusion.IntervalDyadicReal RectangleCover

def coord (lo hi : ℤ) : I := finite (scaled lo) (scaled hi)
def mid (lo hi : ℤ) : I := coord ((lo+hi)/2) ((lo+hi)/2)

private theorem scaled_real (n : ℤ) : Dyadic.toReal (scaled n) = unit n := by
  norm_num [scaled, unit, Dyadic.toReal, Dyadic.toRat_shiftRight']

theorem mem_coord {x : ℝ} {lo hi : ℤ} :
    x ∈ coord lo hi ↔ x ∈ Set.Icc (unit lo) (unit hi) := by
  simp [coord, mem_finite, scaled_real, Set.mem_Icc]

def rowField (j : Fin 2) := if j = 0 then Expr.gx else Expr.gz
def rowX (j : Fin 2) := if j = 0 then Expr.xx else Expr.xz
def rowZ (j : Fin 2) := if j = 0 then Expr.xz else Expr.zz

def enclosure (b : Box) (j : Fin 2) (centered : Bool) : I :=
  let X := coord b.xl b.xu
  let Z := coord b.zl b.zu
  let C := mid b.xl b.xu
  let D := mid b.zl b.zu
  if centered then
    (((rowField j).eval C D).add (((rowX j).eval X Z).mul (X.sub C))).add
      (((rowZ j).eval X Z).mul (Z.sub D))
  else (rowField j).eval X Z

def missesZero (i : I) : Bool :=
  (Option.any (fun l : _root_.Dyadic => 0 < l) i.lb) || (Option.any (fun u : _root_.Dyadic => u < 0) i.ub)

private theorem nonzero_of_misses {v : ℝ} {i : I} (h : v ∈ i) (hm : missesZero i) : v ≠ 0 := by
  rintro rfl
  rcases i with ⟨l,u⟩
  have hh := (Interval.mem_map_iff Dyadic.toReal).mp (mem_iff_mem_map.mp h)
  rcases l with _ | l <;> rcases u with _ | u <;> simp [missesZero] at hm
  all_goals first
    | exact (not_lt_of_ge (hh.2 _ rfl)) (by simpa [Dyadic.toReal] using Dyadic.toReal_lt_toReal.mpr hm)
    | exact (not_lt_of_ge (hh.1 _ rfl)) (by simpa [Dyadic.toReal] using Dyadic.toReal_lt_toReal.mpr hm)
    | rcases hm with h | h
      · exact (not_lt_of_ge (hh.1 _ rfl)) (by simpa [Dyadic.toReal] using Dyadic.toReal_lt_toReal.mpr h)
      · exact (not_lt_of_ge (hh.2 _ rfl)) (by simpa [Dyadic.toReal] using Dyadic.toReal_lt_toReal.mpr h)

private def projection (j : Fin 2) : Plane →L[ℝ] ℝ :=
  if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem row_field_eq (j : Fin 2) (p : Plane) (h : mirrorMap p ∉ Set.range a) :
    (rowField j).real p.1 p.2 = projection j (restrictedField p) := by
  rw [restrictedField_eq p h]
  obtain ⟨hg,hz,_⟩ := Expr.real_components p.1 p.2
  fin_cases j <;> simp [projection, rowField, hg, hz]

private theorem row_jac_eq (j : Fin 2) (t d : Plane) :
    projection j (mirrorJacobian t d) =
      (rowX j).real t.1 t.2 * d.1 + (rowZ j).real t.1 t.2 * d.2 := by
  obtain ⟨_,_,ha,hb,hd⟩ := Expr.real_components t.1 t.2
  fin_cases j <;> simp [projection, rowX, rowZ, mirrorJacobian, ha, hb, hd]

noncomputable def region (b : Box) : Set Plane :=
  Set.Icc (unit b.xl) (unit b.xu) ×ˢ Set.Icc (unit b.zl) (unit b.zu)

private theorem unit_le_iff {l u : ℤ} : unit l ≤ unit u ↔ l ≤ u := by
  unfold unit
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

private def outside (b : Box) (x z : ℤ) : Bool :=
  x < b.xl || b.xu < x || z < b.zl || b.zu < z

def siteFree (b : Box) : Bool :=
  outside b (2^56) 0 && outside b 0 (9*2^53) && outside b 0 (-(9*2^53))

theorem siteFree_sound {b : Box} (h : siteFree b) (p : Plane) (hp : p ∈ region b) :
    mirrorMap p ∉ Set.range a := by
  have outside' {x z : ℤ} (ho : outside b x z) : p ≠ (unit x, unit z) := by
    rintro rfl
    obtain ⟨⟨hx₁,hx₂⟩,⟨hz₁,hz₂⟩⟩ := hp
    change unit b.xl ≤ unit x at hx₁
    change unit x ≤ unit b.xu at hx₂
    change unit b.zl ≤ unit z at hz₁
    change unit z ≤ unit b.zu at hz₂
    simp only [unit_le_iff] at hx₁ hx₂ hz₁ hz₂
    simp [outside] at ho
    omega
  simp [siteFree] at h
  rintro ⟨i,hi⟩
  have ex := congrArg (fun v : Space => v 0) hi
  have ey := congrArg (fun v : Space => v 1) hi
  have ez := congrArg (fun v : Space => v 2) hi
  have h0 := outside' h.1.1
  have h3 := outside' h.1.2
  have h4 := outside' h.2
  norm_num [unit] at h0 h3 h4
  fin_cases i <;> norm_num [a, mirrorMap, mirror] at ex ez ey
  all_goals first
    | exact h0 (Prod.ext ex.symm ez.symm)
    | exact h3 (Prod.ext ex.symm ez.symm)
    | exact h4 (Prod.ext ex.symm ez.symm)

theorem direct_cell_excludes {b : Box} {j : Fin 2} {x z : ℝ} (hp : b.Contains x z)
    (check : missesZero (enclosure b j false)) : mirror x z ∉ equilibria q a := by
  intro he
  have v := (rowField j).sound (mem_coord.mpr hp.1) (mem_coord.mpr hp.2)
  have eqn := row_field_eq j (x,z) he.1
  exact nonzero_of_misses v check (eqn.trans (by rw [restrictedField_zero he, map_zero]))

theorem centered_cell_excludes {b : Box} {j : Fin 2} {x z : ℝ} (hp : b.Contains x z)
    (away : ∀ p ∈ region b, mirrorMap p ∉ Set.range a)
    (check : missesZero (enclosure b j true)) : mirror x z ∉ equilibria q a := by
  let c : Plane := (unit ((b.xl+b.xu)/2), unit ((b.zl+b.zu)/2))
  have midpoint {l u : ℤ} {v : ℝ} (hv : v ∈ Set.Icc (unit l) (unit u)) :
      unit ((l+u)/2) ∈ Set.Icc (unit l) (unit u) := by
    have h := hv.1.trans hv.2
    have order : l ≤ u := unit_le_iff.mp h
    have hl : l ≤ (l+u)/2 := by omega
    have hu : (l+u)/2 ≤ u := by omega
    constructor <;> unfold unit <;> apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast hl
    · exact_mod_cast hu
  have hc : c ∈ region b := ⟨midpoint hp.1, midpoint hp.2⟩
  apply exclude_by_field_row ((convex_Icc _ _).prod (convex_Icc _ _)) away (projection j) hc
    (show (x,z) ∈ region b from hp)
  intro t ht
  have C : c.1 ∈ mid b.xl b.xu := mem_coord.mpr ⟨le_rfl, le_rfl⟩
  have D : c.2 ∈ mid b.zl b.zu := mem_coord.mpr ⟨le_rfl, le_rfl⟩
  have hx := mem_coord.mpr ht.1
  have hz := mem_coord.mpr ht.2
  have h := add_mem (add_mem ((rowField j).sound C D)
    (mul_mem ((rowX j).sound hx hz) (sub_mem (mem_coord.mpr hp.1) C)))
    (mul_mem ((rowZ j).sound hx hz) (sub_mem (mem_coord.mpr hp.2) D))
  have ne := nonzero_of_misses h check
  rw [← row_field_eq j c (away c hc), row_jac_eq]
  simpa [add_assoc] using ne

def numericalOK (c : Reason × Box) : Bool :=
  match c.1 with
  | .field j => missesZero (enclosure c.2 j false)
  | .centered j => siteFree c.2 && missesZero (enclosure c.2 j true)
  | _ => true

end MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
