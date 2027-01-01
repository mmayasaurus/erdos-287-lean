import XingPrimePowerEndpointBarrier
open scoped BigOperators
namespace Erdos287

/-- The quotient condition depends on the chosen reciprocal grid, not
the size of a convenient enclosing LCM. Thus dyadic truncation need
not create artificial high arithmetic constraints. -/
theorem xing_truncated_quotient_iff (A:Finset ℕ) (Y b M:ℕ)
    (hY:Y≤b) (hb:b≤M) (hA:∀ n∈A,0<n∧n≤b):
    (Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n) ↔
      Nat.lcmUpto b/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto b/n := by
  rw [←xing_residual_iff_quotient A Y M (hY.trans hb)
    (fun n hn=>⟨(hA n hn).1,(hA n hn).2.trans hb⟩),
    ←xing_residual_iff_quotient A Y b hY hA]

#print axioms xing_truncated_quotient_iff
end Erdos287
