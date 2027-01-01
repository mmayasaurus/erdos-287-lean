import XingShortRowGeneral
open scoped BigOperators
namespace Erdos287

/-- Choose C=lcmUpto K rather than assume a common cofactor grid.
This removes all ordinary prime rows whose cofactor bound has
small total integer weight. -/
theorem xing_lcm_short_row (A:Finset ℕ) (Y M p K:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hpY:Y<p) (hpM:p≤M)
    (hK: M/p≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ n∈A,0<n∧n≤M)
    (hsmall:K*Nat.lcmUpto K<p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∀ n∈A,¬p∣n := by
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
  have hpc:p.Coprime C:=hp.coprime_iff_not_dvd.mpr hpC
  have hpD:p∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩)
  have hCD:C∣D:=Nat.lcmUpto_dvd_lcmUpto hKM
  have hM:M<p^2:=by
    have hh:M/p<p:=hK.trans_lt hk
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp hh |>.trans_le (by rw [pow_two])
  have hcof:∀ j:ℕ,p*j∈A→j∣C:=by
    intro j hj
    obtain ⟨h0,hjM⟩:=hA _ hj
    have hj0:0<j:=Nat.pos_of_ne_zero (fun hz=>by simp [hz] at h0)
    have hjK:j≤K:=((Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hjM)).trans hK
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj0,hjK⟩)
  have hcount:((Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A)).card≤K:=by
    have hh:=Finset.card_filter_le (Finset.Icc 1 (M/p)) (fun j=>p*j∈A)
    rw [Nat.card_Icc] at hh
    omega
  have hmass:(∑ j∈(Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A),C/j)≤K*C:=by
    calc
      _≤∑ j∈(Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A),C:=Finset.sum_le_sum (fun j _=>Nat.div_le_self _ _)
      _=((Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A)).card*C:=by simp
      _≤K*C:=Nat.mul_le_mul_right _ hcount
  exact xing_short_row_general A Y M p C hY0 hY hp hpY hpM hM hC hpC
    (hpc.mul_dvd_of_dvd_of_dvd hpD hCD) hA hcof (hmass.trans_lt hsmall) hpass

#print axioms xing_lcm_short_row
end Erdos287
