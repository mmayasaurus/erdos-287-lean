import XingLCMTopShortRow
open scoped BigOperators
namespace Erdos287

/-- Use the sum of actual cofactor weights, not the product
of their count and largest possible weight. This also accounts
for the lower endpoint of the denominator interval. -/
theorem xing_interval_top_row_budget (A:Finset ℕ) (a Y M p e K:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ n∈A, a≤n∧n≤M)
    (hsmall:(∑ j∈(Finset.Icc 1 K).filter (fun j=>a≤p^e*j∧p^e*j≤M),Nat.lcmUpto K/j)<p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∀ n∈A,¬p^e∣n := by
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
  have hsub:((Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈A))⊆
      ((Finset.Icc 1 K).filter (fun j=>a≤p^e*j∧p^e*j≤M)):=by
    intro j hj
    obtain ⟨hi,hmem⟩:=Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans hK⟩,hA _ hmem⟩
  have hbound:∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈A),C/j <p:=
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j=>C/j) hsub (fun _ _ _=>Nat.zero_le _)).trans_lt hsmall
  exact xing_top_short_row_general A Y M p e C hY0 hY hp he hpY hpM hM hC hpC
    (hpc.mul_dvd_of_dvd_of_dvd hpD hCD) (fun n hn=>⟨ha.trans_le (hA n hn).1,(hA n hn).2⟩) hcof hbound hpass

#print axioms xing_interval_top_row_budget
end Erdos287
