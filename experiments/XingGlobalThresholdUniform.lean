import XingCarrierGlobalUniform
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- Replace an entire family of threshold inequalities by a single
global binary bound involving the worst quotient scale. -/
theorem xing_global_threshold_uniform (h y w t Y:ℕ)
    (hw:0<w) (hlo:w≤Nat.log 2 (h-y)+1)
    (ht:2*(h/w+1)≤t) (hY:2^t≤Y) :
    ∀ z,h-y≤z→z≤h→2^(2*(z/(Nat.log 2 z+1)+1))≤Y := by
  intro z hzlo hzhi
  have hlog:w≤Nat.log 2 z+1:=hlo.trans (Nat.add_le_add_right (Nat.log_mono_right hzlo) 1)
  exact (xing_global_threshold w h z t hw hzhi hlog ht).trans hY

#print axioms xing_global_threshold_uniform
end Erdos287
