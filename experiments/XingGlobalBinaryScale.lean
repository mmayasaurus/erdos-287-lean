import XingCarrierWidthFromBase
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- The quotient scale is uniformly large when H is a fixed positive
power of the global scale and the additional prime power is smaller. -/
theorem xing_quotient_binary_scale (n h y H a:ℕ)
    (ha:0<a) (hHlo:2^h≤H) (hA:a≤2^y) (hy:y≤h) :
    2^(h-y)≤H/a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  calc
    _≤2^(h-y)*2^y:=Nat.mul_le_mul_left _ hA
    _=2^h:=by rw [←pow_add,Nat.sub_add_cancel hy]
    _≤_:=hHlo

/-- The carrier threshold can be controlled by a global log-scale lower
bound for the quotient, avoiding dependence on each specific row. -/
theorem xing_global_threshold (w h z y:ℕ)
    (hw:0<w) (hz:z≤h) (hl:w≤Nat.log 2 z+1)
    (hy:2*(h/w+1)≤y) :
    2^(2*(z/(Nat.log 2 z+1)+1))≤2^y := by
  have hd:z/(Nat.log 2 z+1)≤h/w:=
    (Nat.div_le_div_left hl hw).trans (Nat.div_le_div_right hz)
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 1)).trans hy)

#print axioms xing_quotient_binary_scale
#print axioms xing_global_threshold
end Erdos287
