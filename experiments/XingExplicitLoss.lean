import XingSupplyScaleExtraction
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A simple power-of-two overhead covers all prime-count and binomial
losses at once. The exact loss exponent can be chosen logarithmically. -/
theorem xing_log_overhead (j r:ℕ) (hr:0<r)
    (hcost:16*(j+1)*r≤2^j) :
    ∃ b≤j,16*(j+1)*r≤2^b ∧ b≤Nat.log 2 (16*(j+1)*r)+1 := by
  let v:=16*(j+1)*r
  have hv:0<v:=by dsimp [v]; positivity
  by_cases h: v≤2^(Nat.log 2 v)
  · refine ⟨Nat.log 2 v,?_,h,by dsimp [v]; omega⟩
    exact Nat.log_mono_right hcost |>.trans_eq (Nat.log_pow (by decide : 1<2) j)
  · refine ⟨Nat.log 2 v+1,?_,?_,le_rfl⟩
    · have hlt:Nat.log 2 v<j:=by
        by_contra! hh
        exact h (hcost.trans (Nat.pow_le_pow_right (by decide) hh))
      omega
    · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) v).le

#print axioms xing_log_overhead
end Erdos287
