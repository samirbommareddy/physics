import MathProver.Problems.MaxwellFiveEqualCharges.MirrorRoots
import MathProver.Problems.MaxwellFiveEqualCharges.Orbit

namespace MathProver.Problems.MaxwellFiveEqualCharges

/-- The frozen five-unit-charge configuration admits at least eighteen distinct
nondegenerate equilibria. -/
theorem claimA_verified : ClaimA := by
  obtain ⟨p,hp,he⟩ := inner_root
  obtain ⟨v,hv,hf⟩ := outer_root
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hp hv
  obtain ⟨⟨px_lo,px_hi⟩,pz_lo,pz_hi⟩ := hp
  obtain ⟨⟨vx_lo,vx_hi⟩,vz_lo,vz_hi⟩ := hv
  exact claimA_of_mirror_roots (by linarith) (by linarith) (by linarith) (by linarith) he hf

end MathProver.Problems.MaxwellFiveEqualCharges
