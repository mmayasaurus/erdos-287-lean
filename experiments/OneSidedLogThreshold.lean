import OneSidedPrimeContact
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287

/-- Explicit logarithmic sufficient condition using the library's
Chebyshev bound for the LCM, rather than factorial growth. -/
theorem short_row_log_bound (H q:ℕ) (hH:0<H)
    (hlog:(Real.log 4+4)*(H:ℝ)+Real.log H<Real.log q) :
    (∑ c∈Finset.Icc 1 H,Nat.lcmUpto H/c)<q := by
  have hD:0<Nat.lcmUpto H:=Nat.lcmUpto_pos _
  have hsum:(∑ c∈Finset.Icc 1 H,Nat.lcmUpto H/c)≤H*Nat.lcmUpto H:=by
    calc
      _≤∑ c∈Finset.Icc 1 H,Nat.lcmUpto H:=Finset.sum_le_sum (fun _ _=>Nat.div_le_self _ _)
      _=_:=by simp
  have hpsi:=Chebyshev.psi_le_const_mul_self (x:=(H:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have hlogprod:Real.log ((H:ℝ)*Nat.lcmUpto H)<Real.log q:=by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have hq:0<q:=by
    by_contra! hh
    have hq0:q=0:=by omega
    have hlogH:0≤Real.log H:=Real.log_nonneg (by exact_mod_cast hH)
    have h4:0≤Real.log 4:=Real.log_nonneg (by norm_num)
    have hp:0≤(Real.log 4+4)*(H:ℝ):=mul_nonneg (by linarith) (by positivity)
    simp [hq0] at hlog
    linarith
  have hlt:((H:ℝ)*Nat.lcmUpto H)<q:=
    (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hq)).mp hlogprod
  exact hsum.trans_lt (by exact_mod_cast hlt)

theorem one_sided_log_contact (A:Finset ℕ) (a M p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpa:a≤p) (hpM:p<M) (hpHalf:M<2*p)
    (hqM:q≤M) (hqh:M<q*q) (hqd:q∣p+1)
    (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hlog:(Real.log 4+4)*(M/q:ℕ)+Real.log (M/q:ℕ)<Real.log q)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0) : False := by
  exact one_sided_prime_contact A a M p q hp hq hpa hpM hpHalf hqM hqh hqd ha hA hg
    (short_row_log_bound (M/q) q (Nat.div_pos hqM hq.pos) hlog) hppass hqpass
#print axioms short_row_log_bound
#print axioms one_sided_log_contact
end Erdos287
