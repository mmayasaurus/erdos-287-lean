import PengWidthOnlyColorBound
open scoped BigOperators
namespace Erdos287
/-- The width constraint alone bounds the number of vertices,
regardless of translation, even when the CRT witness is enormous. -/
theorem peng_width_color_log (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (hu:0<u) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤r*(Nat.log 2 H+1)+1 := by
  have hH:H<2^(Nat.log 2 H+1):=Nat.lt_pow_succ_log_self (by decide) _
  have h:=peng_width_only_color_bound A E u H r (Nat.log 2 H+1) hu hmax hH hdiv hsym hcap
  have hsum:(∑ c∈Finset.range (Nat.log 2 H+1),min r (H/2^(c+1)+1))≤
    r*(Nat.log 2 H+1):=by
    calc
      _ ≤ ∑ c∈Finset.range (Nat.log 2 H+1),r := Finset.sum_le_sum (fun _ _=>min_le_left _ _)
      _ = _ := by simp [mul_comm]
  omega
#print axioms peng_width_color_log
end Erdos287
