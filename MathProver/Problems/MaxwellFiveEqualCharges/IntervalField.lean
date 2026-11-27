import MathProver.Problems.MaxwellFiveEqualCharges.AxisBounds
import MathProver.Problems.MaxwellFiveEqualCharges.Mirror

namespace MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
open Inclusion Inclusion.IntervalDyadicReal

abbrev I := Inclusion.Interval _root_.Dyadic

def finite (a b : _root_.Dyadic) : I := ⟨a,b⟩

theorem mem_finite {x : ℝ} {a b : _root_.Dyadic} :
    x ∈ finite a b ↔ Dyadic.toReal a ≤ x ∧ x ≤ Dyadic.toReal b := by
  change ((a.toRat : ℝ) : WithBot ℝ) ≤ ↑x ∧ (x : WithTop ℝ) ≤ ↑(b.toRat : ℝ) ↔ _
  simp [Dyadic.toReal]

/-- Integer square root supplies a candidate. The evaluator checks both
endpoint inequalities, returning an unbounded interval on failure. -/
def approx (d : _root_.Dyadic) : ℤ :=
  (Nat.sqrt (⌊(2^112 : ℚ) / d.toRat⌋.toNat) : ℤ)

def scaled (v : ℤ) : _root_.Dyadic := (v : _root_.Dyadic) >>> (56 : ℤ)

def invSqrt (i : I) : I :=
  match i.lb, i.ub with
  | some a, some b =>
    let l := scaled (approx b)
    let u := scaled (approx a + 1)
    if 0 < a ∧ 0 < l ∧ 0 < u ∧ b*l^2 ≤ 1 ∧ 1 ≤ a*u^2 then finite l u
    else Interval.univ _
  | _, _ => Interval.univ _

theorem mem_invSqrt {x : ℝ} {i : I} (hx : x ∈ i) : (Real.sqrt x)⁻¹ ∈ invSqrt i := by
  rcases i with ⟨a,b⟩
  cases a with
  | bot => exact Interval.mem_map_univ _ _
  | coe a =>
    cases b with
    | top => exact Interval.mem_map_univ _ _
    | coe b =>
      obtain ⟨hax, hxb⟩ := mem_finite.mp hx
      unfold invSqrt
      dsimp only
      split_ifs with h
      · apply mem_finite.mpr
        obtain ⟨ha,hl,hu,hb,ha'⟩ := h
        have pos {d : _root_.Dyadic} (h : 0 < d) : 0 < Dyadic.toReal d := by
          simpa [Dyadic.toReal] using Dyadic.toReal_lt_toReal.mpr h
        have H₁ := Dyadic.toReal_le_toReal.mpr hb
        have H₂ := Dyadic.toReal_le_toReal.mpr ha'
        simp only [Dyadic.toReal_mul, Dyadic.toReal_pow] at H₁ H₂
        change _ ≤ (1 : ℝ) at H₁
        change (1 : ℝ) ≤ _ at H₂
        exact invSqrt_bounds ((pos ha).trans_le hax) (pos hl) (pos hu)
          ((mul_le_mul_of_nonneg_right hxb (sq_nonneg _)).trans H₁)
          (H₂.trans (mul_le_mul_of_nonneg_right hax (sq_nonneg _)))
      · exact Interval.mem_map_univ _ _

/-- Syntax shared by the exact real field and its interval evaluation. -/
inductive Expr
  | x | z | lit (n : ℤ) (prec : ℕ)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr)
  | pow (a : Expr) (n : ℕ) | radius (a : Expr)

noncomputable def Expr.real (x z : ℝ) : Expr → ℝ
  | .x => x
  | .z => z
  | .lit n k => (n : ℝ) / 2^k
  | .add a b => a.real x z + b.real x z
  | .sub a b => a.real x z - b.real x z
  | .mul a b => a.real x z * b.real x z
  | .pow a n => a.real x z ^ n
  | .radius a => (Real.sqrt (a.real x z))⁻¹

def Expr.eval (x z : I) : Expr → I
  | .x => x
  | .z => z
  | .lit n k => Interval.singleton ((n : _root_.Dyadic) >>> (k : ℤ))
  | .add a b => (a.eval x z).add (b.eval x z)
  | .sub a b => (a.eval x z).sub (b.eval x z)
  | .mul a b => (a.eval x z).mul (b.eval x z)
  | .pow a n => (a.eval x z).pow n
  | .radius a => invSqrt (a.eval x z)

theorem Expr.sound {x z : ℝ} {X Z : I} (hx : x ∈ X) (hz : z ∈ Z) (e : Expr) :
    e.real x z ∈ e.eval X Z := by
  induction e with
  | x => exact hx
  | z => exact hz
  | lit n k =>
    apply mem_finite.mpr
    simp only [real, Dyadic.toReal, Dyadic.toRat_shiftRight']
    norm_cast
    simp [Rat.divInt_eq_div]
  | add _ _ a b => exact add_mem a b
  | sub _ _ a b => exact sub_mem a b
  | mul _ _ a b => exact mul_mem a b
  | pow _ n a => exact pow_mem n a
  | radius _ a => exact mem_invSqrt a

end MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
