import XingOddComplementValuation
open scoped BigOperators
namespace Erdos287

/-- A short row with cofactors 1 and 2 contributes 0, 1, 2, or 3
units of the weight at 2p. If p>3 only the empty row can pass the
odd-LCM quotient when p lies above the smooth threshold. -/
theorem xing_short_row_quotient (A:Finset ℕ) (Y M p:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hp3:3<p) (hpY:Y<p)
    (hhi:2*p≤M) (hbound:M<3*p) (hA:∀ n∈A,0<n∧n≤M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    p∉A∧2*p∉A := by
  classical
  let D:=Nat.lcmUpto M
  let w:=D/(2*p)
  have hlog:Nat.log p M=1:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using (show p≤M by omega))
    exact hbound.trans_le (by change 3*p≤p^2; nlinarith)
  have hdp:2*p∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hhi⟩)
  have hw0:0<w:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hdp) (by omega)
  have hw:w*(2*p)=D:=Nat.div_mul_cancel hdp
  have hval:=congrArg (fun n:ℕ=>n.factorization p) hw
  change (w*(2*p)).factorization p=(Nat.lcmUpto M).factorization p at hval
  rw [Nat.factorization_mul hw0.ne' (by omega : 2*p≠0),Finsupp.add_apply,Nat.factorization_lcmUpto M hp,hlog] at hval
  have hfac:1≤(2*p).factorization p:=(hp.pow_dvd_iff_le_factorization (by omega : 2*p≠0)).mp (by simp [dvd_mul_left])
  have hnot:¬p∣w:=by
    intro hd
    have hle:1≤w.factorization p:=(hp.pow_dvd_iff_le_factorization hw0.ne').mp (by simpa using hd)
    omega
  have hpw:D/p=2*w:=by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    have hpd:p∣D:=(dvd_mul_left p 2).trans hdp
    rw [Nat.div_mul_cancel hpd,←hw]
    ring
  let T:=(A.erase p).erase (2*p)
  have hzero:∀ n∈T,p∣D/n:=by
    intro n hn
    have hnA:n∈A:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
    have hneq1:n≠p:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)
    have hneq2:n≠2*p:=Finset.ne_of_mem_erase hn
    obtain ⟨hn0,hnM⟩:=hA n hnA
    have hnnot:¬p∣n:=by
      rintro ⟨j,hj⟩
      have hj0:0<j:=by
        by_contra! h
        have he:j=0:=by omega
        simp [he] at hj
        omega
      have hj3:j<3:=by
        by_contra! h
        have hh:=Nat.mul_le_mul_left p h
        rw [←hj] at hh
        omega
      have hc:j=1∨j=2:=by omega
      rcases hc with rfl|rfl
      · exact hneq1 (by simpa using hj)
      · exact hneq2 (by simpa [mul_comm] using hj)
    have hf:n.factorization p=0:=by
      by_contra hh
      exact hnnot (Nat.dvd_of_factorization_pos hh)
    have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hnM⟩)
    have hdn0:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnd) hn0
    have he:=congrArg (fun n:ℕ=>n.factorization p) (Nat.div_mul_cancel hnd)
    change (D/n*n).factorization p=(Nat.lcmUpto M).factorization p at he
    rw [Nat.factorization_mul hdn0.ne' hn0.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp,hlog,hf] at he
    exact Nat.dvd_of_factorization_pos (by omega)
  have hT:p∣∑ n∈T,D/n:=Finset.dvd_sum hzero
  have hrow: p^(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∣∑ n∈A,D/n:=
    (xing_quotient_pass_iff_rows Y M _ hY hY0).mp hpass p hp
  have hlogY:Nat.log p Y=0:=Nat.log_of_lt hpY
  have hpdiv:p∣∑ n∈A,D/n:=by
    have hpne:p≠2:=by omega
    simpa [hpne,hlog,hlogY] using hrow
  by_cases h1:p∈A <;> by_cases h2:2*p∈A
  · have hm:2*p∈A.erase p:=Finset.mem_erase.mpr ⟨by omega,h2⟩
    have he1:=Finset.sum_erase_add A (fun n=>D/n) h1
    have he2:=Finset.sum_erase_add (A.erase p) (fun n=>D/n) hm
    change (∑ n∈T,D/n)+w=_ at he2
    rw [←he1,←he2,hpw] at hpdiv
    have he:(∑ n∈T,D/n)+w+2*w=(∑ n∈T,D/n)+3*w:=by ring
    rw [he] at hpdiv
    have hd:p∣3*w:=(Nat.dvd_add_iff_left hT).mpr (by simpa [Nat.add_comm] using hpdiv)
    exact False.elim ((hp.dvd_mul.mp hd).elim (fun h=>by have hh:=Nat.le_of_dvd (by decide : 0<3) h;omega) hnot)
  · have he:=Finset.sum_erase_add A (fun n=>D/n) h1
    have hnot2:2*p∉A.erase p:=fun h=>h2 (Finset.mem_of_mem_erase h)
    have ht:T=A.erase p:=Finset.erase_eq_of_notMem hnot2
    rw [←he,←ht,hpw] at hpdiv
    have hd:p∣2*w:=(Nat.dvd_add_iff_left hT).mpr (by simpa [Nat.add_comm] using hpdiv)
    exact False.elim ((hp.dvd_mul.mp hd).elim (fun h=>by have hh:=Nat.le_of_dvd (by decide : 0<2) h;omega) hnot)
  · have ht:T=A.erase (2*p):=by dsimp [T];rw [Finset.erase_eq_of_notMem h1]
    have he:=Finset.sum_erase_add A (fun n=>D/n) h2
    rw [←he,←ht] at hpdiv
    exact False.elim (hnot ((Nat.dvd_add_iff_left hT).mpr (by simpa [Nat.add_comm] using hpdiv)))
  · exact ⟨h1,h2⟩

#print axioms xing_short_row_quotient
end Erdos287
