import XingOddLCMExact
import FrozenQuantumSum
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

theorem xing_odd_lcm_dvd_full (Y M:ℕ) (hY:Y≤M):
    xingOddLCM Y∣Nat.lcmUpto M := by
  unfold xingOddLCM
  apply Finset.lcm_dvd
  intro n hn
  have hh: n≤Y∧n%2=1 := (xing_odd_mem Y n).mp hn
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hh.1.trans hY⟩)

/-- Abstract arithmetic form; keep the LCM expressions opaque. -/
theorem xing_residual_grid_arithmetic (N C Q:ℕ) (hC:0<C) (hQ:0<Q):
    (∃ r:ℤ,(1:ℚ)-(N:ℚ)/(C*Q)=(r:ℚ)/Q) ↔ C∣N := by
  have hc:(0:ℚ)<C:=by exact_mod_cast hC
  have hq:(0:ℚ)<Q:=by exact_mod_cast hQ
  constructor
  · rintro ⟨r,hr⟩
    have he:(N:ℚ)=(C:ℚ)*((Q:ℚ)-r):=by
      field_simp [hc.ne',hq.ne'] at hr
      linarith
    have hz: (N:ℤ)=(C:ℤ)*((Q:ℤ)-r):=by exact_mod_cast he
    exact Int.natCast_dvd_natCast.mp ⟨(Q:ℤ)-r,hz⟩
  · rintro ⟨n,hn⟩
    refine ⟨(Q:ℤ)-n,?_⟩
    rw [hn]
    push_cast
    field_simp

theorem xing_residual_iff_quotient (S:Finset ℕ) (Y M:ℕ) (hY:Y≤M)
    (hS:∀ n∈S,0<n∧n≤M):
    (∃ r:ℤ,(1:ℚ)-∑ n∈S,(1:ℚ)/n=(r:ℚ)/(xingOddLCM Y:ℚ)) ↔
      Nat.lcmUpto M/xingOddLCM Y∣∑ n∈S,Nat.lcmUpto M/n := by
  let Q:=xingOddLCM Y
  let D:=Nat.lcmUpto M
  let C:=D/Q
  let N:=∑ n∈S,D/n
  have hQ:0<Q:=xing_odd_lcm_pos Y
  have hD:0<D:=Nat.lcmUpto_pos M
  have hd:Q∣D:=xing_odd_lcm_dvd_full Y M hY
  have hC:0<C:=Nat.div_pos (Nat.le_of_dvd hD hd) hQ
  have he:C*Q=D:=Nat.div_mul_cancel hd
  have hDq:(0:ℚ)<D:=by exact_mod_cast hD
  have hsum: (∑ n∈S,(1:ℚ)/n)*(D:ℚ)=(N:ℚ):=
    free_sum_grid S D hD (fun n hn=>⟨(hS n hn).1,Finset.dvd_lcm (Finset.mem_Icc.mpr (hS n hn))⟩)
  have heq:(∑ n∈S,(1:ℚ)/n)=(N:ℚ)/(D:ℚ):=(eq_div_iff hDq.ne').mpr hsum
  change (∃ r:ℤ,(1:ℚ)-∑ n∈S,(1:ℚ)/n=(r:ℚ)/Q)↔C∣N
  rw [heq,←he,Nat.cast_mul]
  exact xing_residual_grid_arithmetic N C Q hC hQ

#print axioms xing_odd_lcm_dvd_full
#print axioms xing_residual_grid_arithmetic
#print axioms xing_residual_iff_quotient
end Erdos287
