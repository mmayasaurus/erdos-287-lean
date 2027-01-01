import XingOddComplementValuation
import XingParityWallReserve
open scoped BigOperators
namespace Erdos287

/-- The naive parity wall cannot be a compatible starting pattern if it
contains a selected even large-prime double with no other selected
multiple. The odd reserve cannot repair this pole. -/
theorem xing_parity_wall_unique_pole (a M Y p:ℕ) (F:Finset ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hp3:3≤p) (hpY:Y<p)
    (hlo:a≤2*p) (hhi:2*p≤M) (hbound:M<3*p)
    (hkeep:2*p∉F) (hodd:p∉xingParityBaseline a M F):
    ¬Nat.lcmUpto M/xingOddLCM Y∣
      ∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n := by
  classical
  let A:=xingParityBaseline a M F
  let D:=Nat.lcmUpto M
  have hp2: p≤M:=by omega
  have h2p:2*p∈A:=by
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,by omega,hkeep⟩)
  have hpa:∀ n∈A,n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have hpos:∀ n∈A,0<n:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact ha.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    · exact ha.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  have huniq:∀ n∈A,n≠2*p→¬p∣n:=by
    intro n hn hne hdiv
    obtain ⟨j,hj⟩:=hdiv
    have h0:0<j:=by
      by_contra! H
      have hzero:j=0:=by omega
      simp [hzero] at hj
      exact (hpos n hn).ne' hj
    have hj3:j<3:=by
      by_contra! H
      have H':3*p≤p*j:=by nlinarith [hp.pos]
      have hN:=hpa n hn
      omega
    have hh:j=1∨j=2:=by omega
    rcases hh with he|he
    · have hnp:n=p:=by simpa [he] using hj
      exact hodd (hnp ▸ hn)
    · exact hne (by simpa [he,mul_comm] using hj)
  -- The full numerator has exactly one term not divisible by p.
  have hlog:Nat.log p M=1:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hp2)
    calc
      M<3*p:=hbound
      _≤p^2:=by nlinarith
  have weight_val (n:ℕ) (hn:0<n∧n≤M):(D/n).factorization p+n.factorization p=Nat.log p M:=by
    have hd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
    have hw:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
    have h:=congrArg (fun x:ℕ=>x.factorization p) (Nat.div_mul_cancel hd)
    change (D/n*n).factorization p=(Nat.lcmUpto M).factorization p at h
    rwa [Nat.factorization_mul hw.ne' hn.1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at h
  have hnon:¬p∣D/(2*p):=by
    intro hd
    have hv:=weight_val (2*p) ⟨by positivity,hhi⟩
    have hfac:1≤(2*p).factorization p:=(hp.pow_dvd_iff_le_factorization (by positivity : 2*p≠0)).mp (by simp [dvd_mul_left])
    have hD:2*p∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hhi⟩)
    have h0:0<D/(2*p):=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hD) (by omega)
    have hval:1≤(D/(2*p)).factorization p:=(hp.pow_dvd_iff_le_factorization h0.ne').mp (by simpa using hd)
    omega
  have hzero:∀ n∈A,n≠2*p→p∣D/n:=by
    intro n hn hne
    have hv:=weight_val n ⟨hpos n hn,hpa n hn⟩
    have hf:n.factorization p=0:=by
      by_contra hh
      exact huniq n hn hne (Nat.dvd_of_factorization_pos hh)
    have hD:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos n hn,hpa n hn⟩)
    have hd0:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hD) (hpos n hn)
    exact (by apply Nat.dvd_of_factorization_pos;omega : p∣D/n)
  intro hpass
  have hrow: p^(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∣∑ n∈A,D/n:=
    (xing_quotient_pass_iff_rows Y M _ hY hY0).mp hpass p hp
  have hlogY:Nat.log p Y=0:=Nat.log_of_lt hpY
  have hpdiv:p∣∑ n∈A,D/n:=by
    have hpne:p≠2:=by omega
    simpa [hpne,hlog,hlogY] using hrow
  have hr:p∣∑ n∈A.erase (2*p),D/n:=Finset.dvd_sum (fun n hn=>hzero n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn))
  have he:=Finset.sum_erase_add A (fun n=>D/n) h2p
  rw [←he] at hpdiv
  exact hnon ((Nat.dvd_add_iff_left hr).mpr (by simpa [Nat.add_comm] using hpdiv))

#print axioms xing_parity_wall_unique_pole
end Erdos287
