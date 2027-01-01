import XingOddComplementValuation
open scoped BigOperators
namespace Erdos287

/-- The exact odd-grid quotient yields the maximal prime-power row rule
at every bounded cofactor count. A row whose scaled positive weight
is less than its prime must be empty. -/
theorem xing_top_short_row_general (A:Finset ℕ) (Y M p e C:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M) (hM:M<p^(e+1))
    (hC:0<C) (hpC:¬p∣C) (hCD:p^e*C∣Nat.lcmUpto M)
    (hA:∀ n∈A,0<n∧n≤M)
    (hcof:∀ j:ℕ,p^e*j∈A→j∣C)
    (hsmall:(∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈A),C/j)<p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∀ n∈A,¬p^e∣n := by
  classical
  let D:=Nat.lcmUpto M
  let w:=D/(p^e*C)
  let J:=(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈A)
  let T:=A.filter (fun n=>¬p^e∣n)
  have hp0:0<p:=hp.pos
  have hlog:Nat.log p M=e:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow (hpM)
    exact hM
  have hw0:0<w:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hCD) (mul_pos (pow_pos hp.pos e) hC)
  have hw:w*(p^e*C)=D:=Nat.div_mul_cancel hCD
  have hval:=congrArg (fun n:ℕ=>n.factorization p) hw
  change (w*(p^e*C)).factorization p=(Nat.lcmUpto M).factorization p at hval
  rw [Nat.factorization_mul hw0.ne' (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hC.ne'),Finsupp.add_apply,Nat.factorization_lcmUpto M hp,hlog,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hC.ne',Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one] at hval
  have hnot:¬p∣w:=by
    intro hd
    have hh:1≤w.factorization p:=(hp.pow_dvd_iff_le_factorization hw0.ne').mp (by simpa using hd)
    omega
  have hzero:∀ n∈T,p∣D/n:=by
    intro n hn
    obtain ⟨hnA,hnnot⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn0,hnM⟩:=hA n hnA
    have hf:n.factorization p<e:=by
      by_contra! hh
      exact hnnot ((hp.pow_dvd_iff_le_factorization hn0.ne').mpr hh)
    have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hnM⟩)
    have hdn0:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnd) hn0
    have he:=congrArg (fun n:ℕ=>n.factorization p) (Nat.div_mul_cancel hnd)
    change (D/n*n).factorization p=(Nat.lcmUpto M).factorization p at he
    rw [Nat.factorization_mul hdn0.ne' hn0.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp,hlog] at he
    exact Nat.dvd_of_factorization_pos (by omega)
  have hT:p∣∑ n∈T,D/n:=Finset.dvd_sum hzero
  have hrow: p^(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∣∑ n∈A,D/n:=
    (xing_quotient_pass_iff_rows Y M _ hY hY0).mp hpass p hp
  have hlogY:Nat.log p Y<e:=by
    by_contra! h
    exact (not_le_of_gt hpY) ((Nat.pow_le_pow_right hp.pos h).trans (Nat.pow_log_le_self p hY0.ne'))
  have hpdiv:p∣∑ n∈A,D/n:=by
    exact (dvd_pow_self p (by split <;> omega)).trans hrow
  have hsplit:A=T∪J.image (fun j=>p^e*j):=by
    ext n
    constructor
    · intro hn
      by_cases hd:p^e∣n
      · obtain ⟨j,hj⟩:=hd
        have hh:=hA n hn
        have hj0:0<j:=by
          by_contra! he
          have hzero:j=0:=by omega
          simp [hzero] at hj;omega
        have hjM:j≤M/p^e:= (Nat.le_div_iff_mul_le (pow_pos hp0 e)).2 (by rw [Nat.mul_comm,←hj];exact hh.2)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0,hjM⟩,by rwa [←hj]⟩,hj.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hd⟩)
    · intro hn
      rcases Finset.mem_union.mp hn with h|h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hj).2
  have hdj:Disjoint T (J.image (fun j=>p^e*j)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hn).2 (dvd_mul_right (p^e) j)
  have hsum:∑ n∈J.image (fun j=>p^e*j),D/n=w*(∑ j∈J,C/j):=by
    rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left (pow_pos hp0 e) h),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hja: p^e*j∈A:=(Finset.mem_filter.mp hj).2
    have hj0:0<j:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hd:p^e*j∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA _ hja))
    have hc:=Nat.div_mul_cancel (hcof j hja)
    apply Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos hp0 e) hj0)
    rw [Nat.div_mul_cancel hd,←hw]
    calc
      w*(p^e*C)=w*(p^e*((C/j)*j)):=by rw [hc]
      _=w*(C/j)*(p^e*j):=by ring
  rw [hsplit,Finset.sum_union hdj,hsum] at hpdiv
  have hh:p∣w*(∑ j∈J,C/j):=(Nat.dvd_add_iff_left hT).mpr (by simpa [Nat.add_comm] using hpdiv)
  have hjdiv:p∣∑ j∈J,C/j:=(hp.dvd_mul.mp hh).resolve_left hnot
  have hjzero:∑ j∈J,C/j=0:=by
    by_contra! hz
    have hle:=Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hjdiv
    exact (not_lt_of_ge hle) hsmall
  intro n hn hd
  obtain ⟨j,hj⟩:=hd
  have hh:=hA n hn
  have hj0:0<j:=by
    by_contra! he
    have hz:j=0:=by omega
    simp [hz] at hj;omega
  have hjM:j≤M/p^e:=(Nat.le_div_iff_mul_le (pow_pos hp0 e)).2 (by rw [Nat.mul_comm,←hj];exact hh.2)
  have hjmem:j∈J:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0,hjM⟩,by rwa [←hj]⟩
  have hjd:j∣C:=hcof j (by rwa [←hj])
  have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC hjd) hj0
  have hle:C/j≤∑ j∈J,C/j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hjmem
  omega

#print axioms xing_top_short_row_general
end Erdos287
