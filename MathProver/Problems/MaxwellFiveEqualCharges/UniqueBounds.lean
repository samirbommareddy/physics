import MathProver.Problems.MaxwellFiveEqualCharges.SpecialCells
import MathProver.Problems.MaxwellFiveEqualCharges.AxisBounds

namespace MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover

def Entries (x z a b d : ℝ) : Prop :=
  let A := mirrorXX x z
  let B := mirrorXZ x z
  let D := mirrorZZ x z
  |1-(a*A+b*B)| ≤ 0.25 ∧ |a*B+b*D| ≤ 0.25 ∧
  |b*A+d*B| ≤ 0.25 ∧ |1-(b*B+d*D)| ≤ 0.25

theorem entries0 {x z : ℝ} (hp : (rootSquare 0).Contains x z) :
    Entries x z (10.49) (0) (-5.24) := by
  obtain ⟨hx, hz⟩ := hp
  have hx' : x ∈ Set.Icc (-0.000244143) (0.000244143) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz' : z ∈ Set.Icc (-0.000244143) (0.000244143) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA : mirrorA x z ∈ Set.Icc (0.999755884) (1.000244205) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc (0.999877889) (1.000122067) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc (0.888696004) (0.889081836) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc (0.888696004) (0.889081836) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hXX : mirrorXX x z ∈ Set.Icc (0.085453818) (0.10522877) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hXZ : mirrorXZ x z ∈ Set.Icc (-0.000003072) (0.000003072) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hZZ : mirrorZZ x z ∈ Set.Icc (-0.19944928) (-0.181885911) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold Entries
  dsimp only
  repeat' apply And.intro
  all_goals dyadic_interval [prec := 64]

theorem entries1 {x z : ℝ} (hp : (rootSquare 1).Contains x z) :
    Entries x z (-5.24) (0) (2.62) := by
  obtain ⟨hx, hz⟩ := hp
  have hx' : x ∈ Set.Icc (-0.000244143) (0.000244143) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz' : z ∈ Set.Icc (0.145819989) (0.146308275) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA : mirrorA x z ∈ Set.Icc (0.989229314) (0.989771483) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc (0.989347504) (0.98965314) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc (1.021262643) (1.021772206) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc (0.78659126) (0.786893511) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hXX : mirrorXX x z ∈ Set.Icc (-0.201283393) (-0.180186618) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hXZ : mirrorXZ x z ∈ Set.Icc (-0.001715605) (0.001714893) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hZZ : mirrorZZ x z ∈ Set.Icc (0.370382951) (0.392593789) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold Entries
  dsimp only
  repeat' apply And.intro
  all_goals dyadic_interval [prec := 64]

theorem entries2 {x z : ℝ} (hp : (rootSquare 2).Contains x z) :
    Entries x z (-10.59) (0) (-5.14) := by
  obtain ⟨hx, hz⟩ := hp
  have hx' : x ∈ Set.Icc (-0.017363913) (-0.016875627) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz' : z ∈ Set.Icc (-0.000244143) (0.000244143) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA : mirrorA x z ∈ Set.Icc (0.982932416) (0.983404436) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc (1.008400056) (1.008641954) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc (0.888590234) (0.888981781) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc (0.888590234) (0.888981781) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hXX : mirrorXX x z ∈ Set.Icc (-0.103908833) (-0.084866311) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hXZ : mirrorXZ x z ∈ Set.Icc (-0.00014116) (0.00014116) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hZZ : mirrorZZ x z ∈ Set.Icc (-0.20334888) (-0.185714805) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold Entries
  dsimp only
  repeat' apply And.intro
  all_goals dyadic_interval [prec := 64]

theorem entries3 {x z : ℝ} (hp : (rootSquare 3).Contains x z) :
    Entries x z (6.55) (2.88) (3.57) := by
  obtain ⟨hx, hz⟩ := hp
  have hx' : x ∈ Set.Icc (0.042888308) (0.043376594) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz' : z ∈ Set.Icc (0.155434377) (0.155922663) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA : mirrorA x z ∈ Set.Icc (1.031215752) (1.031811992) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc (0.966930796) (0.967239424) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc (1.030359082) (1.030900287) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc (0.780240016) (0.780547235) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hXX : mirrorXX x z ∈ Set.Icc (0.224712143) (0.248462607) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hXZ : mirrorXZ x z ∈ Set.Icc (-0.193032672) (-0.18821934) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hZZ : mirrorZZ x z ∈ Set.Icc (0.421600028) (0.445064515) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold Entries
  dsimp only
  repeat' apply And.intro
  all_goals dyadic_interval [prec := 64]

theorem entries4 {x z : ℝ} (hp : (rootSquare 4).Contains x z) :
    Entries x z (-1.42) (-1.64) (-1.12) := by
  obtain ⟨hx, hz⟩ := hp
  have hx' : x ∈ Set.Icc (0.173158297) (0.173646583) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz' : z ∈ Set.Icc (0.269449614) (0.2699379) := by
    norm_num [rootSquare, unit, Set.mem_Icc] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA : mirrorA x z ∈ Set.Icc (1.149703538) (1.150517908) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hB : mirrorB x z ∈ Set.Icc (0.885036782) (0.885356198) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hC : mirrorC x z ∈ Set.Icc (1.145482435) (1.146238161) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hD : mirrorD x z ∈ Set.Icc (0.71138711) (0.71166293) := by
    apply invSqrt_bounds <;> first | positivity | dyadic_interval [prec := 64]
  have hXX : mirrorXX x z ∈ Set.Icc (1.007920554) (1.042054685) := by
    unfold mirrorXX mirrorTraceTerm
    dyadic_interval [prec := 64]
  have hXZ : mirrorXZ x z ∈ Set.Icc (-1.507318899) (-1.493091484) := by
    unfold mirrorXZ
    dyadic_interval [prec := 64]
  have hZZ : mirrorZZ x z ∈ Set.Icc (1.285264828) (1.319879516) := by
    unfold mirrorZZ mirrorTraceTerm
    dyadic_interval [prec := 64]
  unfold Entries
  dsimp only
  repeat' apply And.intro
  all_goals dyadic_interval [prec := 64]

end MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
