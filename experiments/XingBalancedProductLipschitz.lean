import XingSignedRowBalancedProduct
import Mathlib.Algebra.Order.Ring.Abs
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
theorem xing_nat_pow_spread (L H k:ℕ) (h:L≤H):
    H^k-L^k≤(H-L)*k*H^(k-1) := by
  have hZ:(L:ℤ)≤H:=by exact_mod_cast h
  have hL:(0:ℤ)≤L:=by positivity
  have hH:(0:ℤ)≤H:=by positivity
  have hp:(L:ℤ)^k≤(H:ℤ)^k:=pow_le_pow_left₀ hL hZ _
  have hs:=abs_pow_sub_pow_le (a:=(H:ℤ)) (b:=(L:ℤ)) (n:=k)
  rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hZ),abs_of_nonneg hH,abs_of_nonneg hL,max_eq_left hZ] at hs
  exact_mod_cast (show ((H^k-L^k:ℕ):ℤ)≤(((H-L)*k*H^(k-1):ℕ):ℤ) from by rw [Nat.cast_sub (Nat.pow_le_pow_left h k),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]; push_cast; exact hs)
#print axioms xing_nat_pow_spread
end
end Erdos287
