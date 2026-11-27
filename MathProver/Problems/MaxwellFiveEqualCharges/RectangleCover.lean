import MathProver.Problems.MaxwellFiveEqualCharges.Statement

namespace MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover

/-- Bounds are integer multiples of 2⁻⁵⁶. Splits use the same floor midpoint
as the certificate producer, including for negative coordinates. -/
structure Box where
  xl : ℤ
  xu : ℤ
  zl : ℤ
  zu : ℤ
deriving DecidableEq

noncomputable def unit (i : ℤ) : ℝ := (i : ℝ) / 2^56

def Box.Contains (b : Box) (x z : ℝ) :=
  x ∈ Set.Icc (unit b.xl) (unit b.xu) ∧ z ∈ Set.Icc (unit b.zl) (unit b.zu)

inductive Reason
  | field (row : Fin 2)
  | centered (row : Fin 2)
  | site (index : Fin 5)
  | root (index : Fin 5)
deriving DecidableEq

inductive Tree
  | leaf (reason : Reason)
  | x (left right : Tree)
  | z (lower upper : Tree)

def Tree.cells : Tree → Box → List (Reason × Box)
  | .leaf r, b => [(r, b)]
  | .x l r, b =>
    let m := (b.xl + b.xu) / 2
    l.cells {b with xu := m} ++ r.cells {b with xl := m}
  | .z l r, b =>
    let m := (b.zl + b.zu) / 2
    l.cells {b with zu := m} ++ r.cells {b with zl := m}

theorem Tree.covers (t : Tree) (b : Box) {x z : ℝ} (h : b.Contains x z) :
    ∃ c ∈ t.cells b, c.2.Contains x z := by
  induction t generalizing b with
  | leaf r => exact ⟨(r,b), by simp [cells], h⟩
  | x l r il ir =>
    rcases le_total x (unit ((b.xl+b.xu)/2)) with hl | hr
    · obtain ⟨c, hc, hp⟩ := il {b with xu := (b.xl+b.xu)/2} ⟨⟨h.1.1, hl⟩, h.2⟩
      exact ⟨c, List.mem_append_left _ hc, hp⟩
    · obtain ⟨c, hc, hp⟩ := ir {b with xl := (b.xl+b.xu)/2} ⟨⟨hr, h.1.2⟩, h.2⟩
      exact ⟨c, List.mem_append_right _ hc, hp⟩
  | z l r il ir =>
    rcases le_total z (unit ((b.zl+b.zu)/2)) with hl | hr
    · obtain ⟨c, hc, hp⟩ := il {b with zu := (b.zl+b.zu)/2} ⟨h.1, ⟨h.2.1, hl⟩⟩
      exact ⟨c, List.mem_append_left _ hc, hp⟩
    · obtain ⟨c, hc, hp⟩ := ir {b with zl := (b.zl+b.zu)/2} ⟨h.1, ⟨hr, h.2.2⟩⟩
      exact ⟨c, List.mem_append_right _ hc, hp⟩

def upperMirror : Box := ⟨-(2^55), 2^56, 0, 9*2^53⟩

end MathProver.Problems.MaxwellFiveEqualCharges.RectangleCover
