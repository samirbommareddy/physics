import MathProver.Problems.MaxwellFiveEqualCharges.IntervalField

namespace MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
namespace Expr

instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩
instance : HPow Expr ℕ Expr := ⟨.pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨.lit n 0⟩

private def dxA := x - 1
private def dxB := x + lit 1 1
private def dzC := z - lit 9 3
private def dzD := z + lit 9 3
private def rA := radius (dxA^2 + z^2)
private def rB := radius (dxB^2 + lit 3 2 + z^2)
private def rC := radius (x^2 + dzC^2)
private def rD := radius (x^2 + dzD^2)

def gx := 0 - dxA*rA^3 - 2*dxB*rB^3 - x*rC^3 - x*rD^3
def gz := 0 - z*rA^3 - 2*z*rB^3 - dzC*rC^3 - dzD*rD^3

-- Keep the trace subtraction within each site's contribution, as in the certificate.
def xx := (3*rA^5*dxA^2 - rA^3) + (6*rB^5*dxB^2 - 2*rB^3) +
  (3*rC^5*x^2 - rC^3) + (3*rD^5*x^2 - rD^3)
def zz := (3*rA^5*z^2 - rA^3) + (6*rB^5*z^2 - 2*rB^3) +
  (3*rC^5*dzC^2 - rC^3) + (3*rD^5*dzD^2 - rD^3)
def xz := 3*rA^5*dxA*z + 6*rB^5*dxB*z + 3*rC^5*x*dzC + 3*rD^5*x*dzD

@[simp] private theorem real_add (a b : Expr) (u v : ℝ) :
    (a+b).real u v = a.real u v + b.real u v := rfl
@[simp] private theorem real_sub (a b : Expr) (u v : ℝ) :
    (a-b).real u v = a.real u v - b.real u v := rfl
@[simp] private theorem real_mul (a b : Expr) (u v : ℝ) :
    (a*b).real u v = a.real u v * b.real u v := rfl
@[simp] private theorem real_pow (a : Expr) (n : ℕ) (u v : ℝ) :
    (a^n).real u v = a.real u v ^ n := rfl
@[simp] private theorem real_num (n : ℕ) (u v : ℝ) :
    (OfNat.ofNat n : Expr).real u v = (n : ℝ) := by
  change (↑(n : ℤ) : ℝ) / 2 ^ (0 : ℕ) = _
  simp

private theorem radii (u v : ℝ) :
    rA.real u v = mirrorA u v ∧ rB.real u v = mirrorB u v ∧
    rC.real u v = mirrorC u v ∧ rD.real u v = mirrorD u v := by
  norm_num [rA,rB,rC,rD,dxA,dxB,dzC,dzD,real,mirrorA,mirrorB,mirrorC,mirrorD]

theorem real_components (u v : ℝ) :
    gx.real u v = mirrorGx u v ∧ gz.real u v = mirrorGz u v ∧
    xx.real u v = mirrorXX u v ∧ xz.real u v = mirrorXZ u v ∧ zz.real u v = mirrorZZ u v := by
  obtain ⟨ha,hb,hc,hd⟩ := radii u v
  norm_num [gx,gz,xx,xz,zz,dxA,dxB,dzC,dzD,ha,hb,hc,hd,
    mirrorGx,mirrorGz,mirrorXX,mirrorXZ,mirrorZZ,mirrorTraceTerm,real]
  (repeat' constructor) <;> ring

end Expr
end MathProver.Problems.MaxwellFiveEqualCharges.IntervalField
