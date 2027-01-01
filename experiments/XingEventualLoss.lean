import XingLogScaleEventually
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- For any desired fixed factor D, both the prime-band exponent and
the aggregate loss are eventually bounded by z/D (up to a unit). -/
theorem xing_eventual_loss (D:ℕ) (hD:0<D) :
    ∀ᶠ z:ℕ in atTop,∀ j≤z/(Nat.log 2 z+1),
      D*(j+1)≤z ∧ D*(j+(2*(Nat.log 2 z+1)+5)*(Nat.log 2 z+1))≤z := by
  filter_upwards [eventually_ge_atTop (2^(2*D):ℕ),
    eventually_log2_pow_le_sqrt (36*D) 2,
    eventually_ge_atTop (4:ℕ),eventually_ge_atTop (2*D:ℕ)] with z hzD hzpoly hz4 hzD'
  intro j hj
  let l:=Nat.log 2 z
  let r:=l+1
  have hlD:2*D≤l:=Nat.le_log_of_pow_le (by decide) hzD
  have hl:1≤l:=by omega
  have hr:0<r:=by dsimp [r];omega
  have hmul:j*r≤z:=(Nat.le_div_iff_mul_le hr).mp hj
  have hjD:(2*D)*j≤z:=by
    have hh:=Nat.mul_le_mul_right j (show 2*D≤r by dsimp [r];omega)
    exact hh.trans (by simpa [mul_comm] using hmul)
  have hhalf:D*j≤z/2:=by rw [Nat.mul_assoc] at hjD;omega
  have hpoly:D*((2*r+5)*r)≤(36*D)*l^2:=by
    have hr2:r≤2*l:=by dsimp [r];omega
    have hr3:2*r+5≤9*l:=by omega
    calc
      _≤D*((9*l)*(2*l)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hr3 hr2)
      _≤_:=by nlinarith
  have hsqrt:z.sqrt≤z/2:=by
    have hsq:=Nat.sqrt_le' z
    have h0:2≤z.sqrt:=Nat.le_sqrt'.mpr (by omega)
    have hh:2*z.sqrt≤z.sqrt^2:=by nlinarith
    omega
  have hbudget:D*((2*r+5)*r)≤z/2:=hpoly.trans (hzpoly.trans hsqrt)
  have hone:D≤z/2:=by omega
  constructor
  · rw [mul_add,mul_one];omega
  · change D*(j+(2*r+5)*r)≤z
    rw [mul_add]
    omega

#print axioms xing_eventual_loss
end Erdos287
