import XingCarrierRational
namespace Erdos287

/-- Every odd prime reaches its full logarithmic exponent in the odd LCM. -/
theorem xing_odd_lcm_exact (Y p:ℕ) (hp:p.Prime) (ho:Odd p) (hY:0<Y):
    (xingOddLCM Y).factorization p=Nat.log p Y := by
  apply le_antisymm
  · exact Nat.le_log_of_pow_le hp.one_lt (xing_odd_lcm_power_bound Y p hp hY)
  · apply (hp.pow_dvd_iff_le_factorization (xing_odd_lcm_pos Y).ne').mp
    apply xing_odd_lcm_contains
    · exact Nat.pow_log_le_self p hY.ne'
    · obtain ⟨a,ha⟩ := ho.pow (n:=Nat.log p Y)
      omega

theorem xing_odd_lcm_odd (Y:ℕ): Odd (xingOddLCM Y) := by
  unfold xingOddLCM
  have h : ((xingOddSet Y).lcm id).factorization 2 = 0 := by
    rw [Finset.factorization_lcm (fun n hn => by
      have h := ((xing_odd_mem Y n).mp hn).2
      simp only [id_eq]; omega)]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro n hn
    have hm:=((xing_odd_mem Y n).mp hn).2
    simp only [id_eq]
    by_contra hh
    have hdiv := Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0)
    omega
  have hnot : ¬2∣(xingOddSet Y).lcm id := by
    intro hd
    have hp : Nat.Prime 2 := by decide
    have hh := (hp.pow_dvd_iff_le_factorization (xing_odd_lcm_pos Y).ne').mp
      (show 2^1∣(xingOddSet Y).lcm id by simpa using hd)
    change 1 ≤ ((xingOddSet Y).lcm id).factorization 2 at hh
    omega
  exact ⟨((xingOddSet Y).lcm id)/2,by omega⟩

#print axioms xing_odd_lcm_exact
#print axioms xing_odd_lcm_odd
end Erdos287
