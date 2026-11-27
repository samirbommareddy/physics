import MathProver.Problems.MaxwellFiveEqualCharges.Mirror
import MathProver.Problems.MaxwellFiveEqualCharges.AxisBounds

namespace MathProver.Problems.MaxwellFiveEqualCharges

/-- Entrywise bounds for the derivative of the preconditioned fixed-point map. -/
def JacobianBox (x z a b d : ℝ) : Prop :=
  let A := mirrorXX x z
  let B := mirrorXZ x z
  let D := mirrorZZ x z
  (1 - (a*A+b*B)) ∈ Set.Icc (-0.01) 0.01 ∧
  (a*B+b*D) ∈ Set.Icc (-0.01) 0.01 ∧
  (b*A+d*B) ∈ Set.Icc (-0.01) 0.01 ∧
  (1 - (b*B+d*D)) ∈ Set.Icc (-0.01) 0.01 ∧
  mirrorYY x z < 0 ∧ A*D-B^2 ≠ 0

def ResidualBox (x z a b d : ℝ) : Prop :=
  (a*mirrorGx x z+b*mirrorGz x z) ∈ Set.Icc (-0.0000001) 0.0000001 ∧
  (b*mirrorGx x z+d*mirrorGz x z) ∈ Set.Icc (-0.0000001) 0.0000001

theorem inner_JacobianBox (x z : ℝ) (hx : x ∈ Set.Icc 0.043131451000 0.043133451000)
    (hz : z ∈ Set.Icc 0.155677520000 0.155679520000) : JacobianBox x z 6.548 2.880 3.575 := by
  have hA : mirrorA x z ∈ Set.Icc 1.031512586892 1.031515029051 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc 0.967084494857 0.967085758968 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc 1.030628534631 1.030630751367 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc 0.780392979611 0.780394237953 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hmirrorXX : mirrorXX x z ∈ Set.Icc (0.236521445757) (0.236638725868) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hmirrorXZ : mirrorXZ x z ∈ Set.Icc (-0.190649049221) (-0.190593859334) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hmirrorZZ : mirrorZZ x z ∈ Set.Icc (0.433267276647) (0.433383385346) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hmirrorYY : mirrorYY x z ∈ Set.Icc (-0.669939981819) (-0.669870851334) := by
    unfold mirrorYY mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold JacobianBox
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dyadic_interval [prec := 64]

theorem inner_ResidualBox (x z : ℝ) (hx : x ∈ Set.Icc 0.043132451000 0.043132451000)
    (hz : z ∈ Set.Icc 0.155678520000 0.155678520000) : ResidualBox x z 6.548 2.880 3.575 := by
  have hA : mirrorA x z ∈ Set.Icc 1.031513807968 1.031513807972 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc 0.967085126911 0.967085126915 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc 1.030629642996 1.030629643000 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc 0.780393608780 0.780393608784 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  unfold ResidualBox mirrorGx mirrorGz
  dyadic_interval [prec := 64]

theorem outer_JacobianBox (x z : ℝ) (hx : x ∈ Set.Icc 0.173401440000 0.173403440000)
    (hz : z ∈ Set.Icc 0.269692757000 0.269694757000) : JacobianBox x z (-1.423) (-1.639) (-1.120) := by
  have hA : mirrorA x z ∈ Set.Icc 1.150108929855 1.150112265466 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc 0.885195834100 0.885197142397 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc 1.145858653004 1.145861748412 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc 0.711524436864 0.711525566594 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hmirrorXX : mirrorXX x z ∈ Set.Icc (1.024894585390) (1.025054396434) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hmirrorXZ : mirrorXZ x z ∈ Set.Icc (-1.500240060421) (-1.500149949851) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hmirrorZZ : mirrorZZ x z ∈ Set.Icc (1.302478300723) (1.302640080082) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hmirrorYY : mirrorYY x z ∈ Set.Icc (-2.327569365737) (-2.327497996062) := by
    unfold mirrorYY mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold JacobianBox
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dyadic_interval [prec := 64]

theorem outer_ResidualBox (x z : ℝ) (hx : x ∈ Set.Icc 0.173402440000 0.173402440000)
    (hz : z ∈ Set.Icc 0.269693757000 0.269693757000) : ResidualBox x z (-1.423) (-1.639) (-1.120) := by
  have hA : mirrorA x z ∈ Set.Icc 1.150110597657 1.150110597661 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc 0.885196488247 0.885196488251 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc 1.145860200704 1.145860200708 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc 0.711525001726 0.711525001730 := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  unfold ResidualBox mirrorGx mirrorGz
  dyadic_interval [prec := 64]

end MathProver.Problems.MaxwellFiveEqualCharges
