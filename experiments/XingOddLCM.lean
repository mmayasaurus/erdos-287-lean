import XingCarrierTarget
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
namespace Erdos287
open scoped BigOperators

def xingOddSet (Y : ℕ) := (Finset.range (Y+1)).filter (fun n => n % 2 = 1)
def xingOddLCM (Y : ℕ) := (xingOddSet Y).lcm id

theorem xing_odd_mem (Y n:ℕ) : n∈xingOddSet Y ↔ n≤Y ∧ n%2=1 := by
  simp [xingOddSet, Nat.lt_succ_iff]

theorem xing_odd_lcm_pos (Y:ℕ) : 0<xingOddLCM Y := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨n, hn, hz⟩ := (Finset.lcm_eq_zero_iff (s:=xingOddSet Y) (f:=id)).mp h
  have hm: n%2=1 := ((xing_odd_mem Y n).mp hn).2
  simp only [id_eq] at hz
  omega

theorem xing_odd_lcm_contains (Y n:ℕ) (hn:n≤Y) (ho:n%2=1) : n∣xingOddLCM Y := by
  exact Finset.dvd_lcm ((xing_odd_mem Y n).mpr ⟨hn,ho⟩)

theorem xing_odd_lcm_power_bound (Y p:ℕ) (hp:p.Prime) (hY:0<Y) :
    p^((xingOddLCM Y).factorization p)≤Y := by
  unfold xingOddLCM
  rw [Finset.factorization_lcm (fun n hn => by
    have h := ((xing_odd_mem Y n).mp hn).2
    simp only [id_eq]; omega)]
  apply (Nat.pow_le_pow_right hp.pos ?_).trans (Nat.pow_log_le_self p hY.ne')
  apply Finset.sup_le
  intro n hn
  have h := (xing_odd_mem Y n).mp hn
  have hn0:0<n := by omega
  exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn0 ((hp.pow_dvd_iff_le_factorization hn0.ne').mpr le_rfl)).trans h.1)

theorem xing_odd_lcm_divisible (Y n:ℕ) (hn:0<n) (ho:n%2=1)
    (hb:boundedPrimePowers n Y) : n∣xingOddLCM Y := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (xingOddLCM Y) n).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have hpk : p%2=1 := by
      by_contra h
      have h2:2∣p := by omega
      have he:p=2 := ((Nat.dvd_prime hp).mp h2).resolve_left (by decide) |>.symm
      subst p
      have h₂:2∣n := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hk
      omega
    apply xing_odd_lcm_contains
    · exact (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn.ne').mp hk)).trans (hb p hp)
    · have hodd : Odd p := ⟨p/2, by omega⟩
      obtain ⟨a,ha⟩ := hodd.pow (n:=k+1)
      omega

#print axioms xing_odd_lcm_pos
#print axioms xing_odd_lcm_contains
#print axioms xing_odd_lcm_power_bound
#print axioms xing_odd_lcm_divisible
end Erdos287
