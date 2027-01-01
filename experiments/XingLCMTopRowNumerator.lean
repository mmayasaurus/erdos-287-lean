import XingTopRowNumerator
open scoped BigOperators
namespace Erdos287

/-- Use the sum of actual cofactor weights, not the product
of their count and largest possible weight. This also accounts
for the lower endpoint of the denominator interval. -/
theorem xing_lcm_top_row_numerator (A:Finset ℕ) (a Y M p e K:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ n∈A, a≤n∧n≤M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    p∣∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈A),Nat.lcmUpto K/j := by
  classical
  let C:=Nat.lcmUpto K
  let D:=Nat.lcmUpto M
  have hC:0<C:=Nat.lcmUpto_pos _
  have hpC:¬p∣C:=by
    intro h
    have hh:1≤C.factorization p:=(hp.pow_dvd_iff_le_factorization hC.ne').mp (by simpa using h)
    change (Nat.lcmUpto K).factorization p≥1 at hh
    rw [Nat.factorization_lcmUpto K hp,Nat.log_of_lt hk] at hh
    omega
  have hpc:(p^e).Coprime C:=(hp.coprime_iff_not_dvd.mpr hpC).pow_left e
  have hpD:p^e∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hpM⟩)
  have hCD:C∣D:=Nat.lcmUpto_dvd_lcmUpto hKM
  have hM:M<p^(e+1):=by
    have hh:M/p^e<p:=hK.trans_lt hk
    rw [pow_succ]
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp hh |>.trans_le (by rw [Nat.mul_comm])
  have hcof:∀ j:ℕ,p^e*j∈A→j∣C:=by
    intro j hj
    obtain ⟨h0,hjM⟩:=hA _ hj
    have hj0:0<j:=Nat.pos_of_ne_zero (fun hz=>by simp [hz] at h0;omega)
    have hjK:j≤K:=((Nat.le_div_iff_mul_le (pow_pos hp.pos e)).2 (by simpa [Nat.mul_comm] using hjM)).trans hK
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj0,hjK⟩)
  exact xing_top_row_numerator A Y M p e C hY0 hY hp he hpY hpM hM hC hpC
    (hpc.mul_dvd_of_dvd_of_dvd hpD hCD) (fun n hn=>⟨ha.trans_le (hA n hn).1,(hA n hn).2⟩) hcof hpass

#print axioms xing_lcm_top_row_numerator
end Erdos287
