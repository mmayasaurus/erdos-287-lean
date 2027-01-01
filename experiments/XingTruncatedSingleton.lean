import XingOddComplementValuation
open scoped BigOperators
namespace Erdos287

/-- The full odd-grid quotient excludes a single high prime carrier. -/
theorem xing_singleton_quotient (A:Finset ℕ) (Y M p:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hpY:Y<p)
    (hhi:p≤M) (hbound:M<2*p) (hA:∀ n∈A,0<n∧n≤M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):p∉A:=by
  classical
  intro hm
  let D:=Nat.lcmUpto M
  have hlog:Nat.log p M=1:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hhi)
    change M<p^2
    nlinarith [hp.two_le]
  have weight_val (n:ℕ) (hn:0<n∧n≤M):(D/n).factorization p+n.factorization p=Nat.log p M:=by
    have hd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
    have hw:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
    have h:=congrArg (fun x:ℕ=>x.factorization p) (Nat.div_mul_cancel hd)
    change (D/n*n).factorization p=(Nat.lcmUpto M).factorization p at h
    rwa [Nat.factorization_mul hw.ne' hn.1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at h
  have hnon:¬p∣D/p:=by
    intro hd
    have hv:=weight_val p ⟨hp.pos,hhi⟩
    have hfac:p.factorization p=1:=hp.factorization_self
    have hD:p∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hhi⟩)
    have h0:0<D/p:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hD) hp.pos
    have hval:1≤(D/p).factorization p:=(hp.pow_dvd_iff_le_factorization h0.ne').mp (by simpa using hd)
    omega
  have hzero:∀ n∈A.erase p,p∣D/n:=by
    intro n hn
    have hnA:=Finset.mem_of_mem_erase hn
    have hne:=Finset.ne_of_mem_erase hn
    have hnnot:¬p∣n:=by
      rintro ⟨j,hj⟩
      have h0:0<j:=by
        by_contra! h
        have he:j=0:=by omega
        simp [he] at hj
        exact (hA n hnA).1.ne' hj
      have h1:j=1:=by
        by_contra h
        have hh:=Nat.mul_le_mul_left p (show 2≤j by omega)
        rw [←hj] at hh
        have hN: n≤M:=(hA n hnA).2
        omega
      exact hne (by simpa [h1] using hj)
    have hv:=weight_val n (hA n hnA)
    have hf:n.factorization p=0:=by
      by_contra hh
      exact hnnot (Nat.dvd_of_factorization_pos hh)
    exact Nat.dvd_of_factorization_pos (by omega)
  have hrow: p^(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∣∑ n∈A,D/n:=
    (xing_quotient_pass_iff_rows Y M _ hY hY0).mp hpass p hp
  have hlogY:Nat.log p Y=0:=Nat.log_of_lt hpY
  have hpdiv:p∣∑ n∈A,D/n:=by
    by_cases h:p=2
    · subst p; simpa [hlog] using hrow
    · simpa [h,hlog,hlogY] using hrow
  have hr:p∣∑ n∈A.erase p,D/n:=Finset.dvd_sum hzero
  rw [←Finset.sum_erase_add A (fun n=>D/n) hm] at hpdiv
  exact hnon ((Nat.dvd_add_iff_left hr).mpr (by simpa [Nat.add_comm] using hpdiv))

#print axioms xing_singleton_quotient
end Erdos287
