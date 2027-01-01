import XingLogScaleSupply
import ProperPowerLogScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- At sufficiently large scales the sole remaining alignment inequality
follows from the elementary logarithmic-power bound. -/
theorem xing_eventual_log_separation (J c:ℕ) :
    ∀ᶠ z:ℕ in atTop,
      (4*(Nat.log 2 z+1)+3)*max J (4*(Nat.log 2 z+1+c+12))≤4*z := by
  let C:=11*(J+4*(c+14))
  filter_upwards [eventually_log2_pow_le_sqrt C 2,eventually_ge_atTop (2:ℕ)] with z hz hz2
  let l:=Nat.log 2 z
  have hl:1≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hz2)
  have h1:4*(l+1)+3≤11*l:=by omega
  have h2:4*(l+1+c+12)≤(J+4*(c+14))*l:=by
    have hh: (J+4*(c+13))≤(J+4*(c+13))*l:=by simpa using Nat.mul_le_mul_left (J+4*(c+13)) hl
    nlinarith
  have h3:J≤(J+4*(c+14))*l:=by
    have hh:J≤J*l:=by simpa using Nat.mul_le_mul_left J hl
    exact hh.trans (Nat.mul_le_mul_right l (by omega))
  have hm:max J (4*(l+1+c+12))≤(J+4*(c+14))*l:=max_le h3 h2
  have ht:(4*(l+1)+3)*max J (4*(l+1+c+12))≤C*l^2:=by
    calc
      _≤(11*l)*((J+4*(c+14))*l):=Nat.mul_le_mul h1 hm
      _=_:=by dsimp [C];ring
  have hZ:z.sqrt≤4*z:=(Nat.sqrt_le_self z).trans (by omega)
  exact ht.trans (hz.trans hZ)

#print axioms xing_eventual_log_separation
end Erdos287
