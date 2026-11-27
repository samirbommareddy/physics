import MathProver.Problems.MaxwellFiveEqualCharges.OrbitCount
import MathProver.Problems.MaxwellFiveEqualCharges.VerifiedCover

namespace MathProver.Problems.MaxwellFiveEqualCharges

theorem Proof.main : Claim :=
  claim_of_mirror_cover RectangleCover.mirror_square_cover

theorem main : Claim := Proof.main

end MathProver.Problems.MaxwellFiveEqualCharges
