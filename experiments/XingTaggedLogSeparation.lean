import XingTaggedScaleAlignment
import XingLogScaleEventually
open Filter
open scoped Topology
namespace Erdos287

/-- A polynomial tag bound in the logarithmic scale costs only an
additional quadratic logarithmic alignment budget. -/
theorem xing_tagged_log_separation (J c d:ℕ):
    ∀ᶠ z:ℕ in atTop,
      (4*(Nat.log 2 z+1)+3)*max J (4*(Nat.log 2 z+1+c+2*(d*(Nat.log 2 z+1))+12))≤4*z := by
  let C:=11*(J+4*(c+14+4*d))
  filter_upwards [eventually_log2_pow_le_sqrt C 2,eventually_ge_atTop (2:ℕ)] with z hz hz2
  let l:=Nat.log 2 z
  have hl:1≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hz2)
  have h1:4*(l+1)+3≤11*l:=by omega
  have h2:4*(l+1+c+2*(d*(l+1))+12)≤(J+4*(c+14+4*d))*l:=by
    have hh:(J+4*(c+13+2*d))≤(J+4*(c+13+2*d))*l:=by simpa using Nat.mul_le_mul_left (J+4*(c+13+2*d)) hl
    nlinarith
  have h3:J≤(J+4*(c+14+4*d))*l:=by
    have hh:J≤J*l:=by simpa using Nat.mul_le_mul_left J hl
    exact hh.trans (Nat.mul_le_mul_right l (by omega))
  have hm:max J (4*(l+1+c+2*(d*(l+1))+12))≤(J+4*(c+14+4*d))*l:=max_le h3 h2
  have ht:(4*(l+1)+3)*max J (4*(l+1+c+2*(d*(l+1))+12))≤C*l^2:=by
    calc
      _≤(11*l)*((J+4*(c+14+4*d))*l):=Nat.mul_le_mul h1 hm
      _=_:=by dsimp [C];ring
  exact ht.trans (hz.trans ((Nat.sqrt_le_self z).trans (by omega)))

#print axioms xing_tagged_log_separation
end Erdos287
