import XingOddComplementValuation
open scoped BigOperators
namespace Erdos287

/-- The exact odd-grid quotient yields the ordinary prime-row rule
at every bounded cofactor count. A row whose scaled positive weight
is less than its prime must be empty. -/
theorem xing_short_row_general (A:Finset ℕ) (Y M p C:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hpY:Y<p) (hpM:p≤M) (hM:M<p^2)
    (hC:0<C) (hpC:¬p∣C) (hCD:p*C∣Nat.lcmUpto M)
    (hA:∀ n∈A,0<n∧n≤M)
    (hcof:∀ j:ℕ,p*j∈A→j∣C)
    (hsmall:(∑ j∈(Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A),C/j)<p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∀ n∈A,¬p∣n := by
  classical
  let D:=Nat.lcmUpto M
  let w:=D/(p*C)
  let J:=(Finset.Icc 1 (M/p)).filter (fun j=>p*j∈A)
  let T:=A.filter (fun n=>¬p∣n)
  have hp0:0<p:=hp.pos
  have hlog:Nat.log p M=1:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hpM)
    exact hM
  have hw0:0<w:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hCD) (mul_pos hp.pos hC)
  have hw:w*(p*C)=D:=Nat.div_mul_cancel hCD
  have hval:=congrArg (fun n:ℕ=>n.factorization p) hw
  change (w*(p*C)).factorization p=(Nat.lcmUpto M).factorization p at hval
  rw [Nat.factorization_mul hw0.ne' (mul_ne_zero hp.ne_zero hC.ne'),Finsupp.add_apply,Nat.factorization_lcmUpto M hp,hlog,
    Nat.factorization_mul hp.ne_zero hC.ne',Finsupp.add_apply,hp.factorization_self] at hval
  have hnot:¬p∣w:=by
    intro hd
    have hh:1≤w.factorization p:=(hp.pow_dvd_iff_le_factorization hw0.ne').mp (by simpa using hd)
    omega
  have hzero:∀ n∈T,p∣D/n:=by
    intro n hn
    obtain ⟨hnA,hnnot⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn0,hnM⟩:=hA n hnA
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
    by_cases h:p=2
    · subst p; simpa [hlog] using hrow
    · simpa [h,hlog,hlogY] using hrow
  have hsplit:A=T∪J.image (fun j=>p*j):=by
    ext n
    constructor
    · intro hn
      by_cases hd:p∣n
      · obtain ⟨j,hj⟩:=hd
        have hh:=hA n hn
        have hj0:0<j:=by
          by_contra! he
          have hzero:j=0:=by omega
          simp [hzero] at hj;omega
        have hjM:j≤M/p:= (Nat.le_div_iff_mul_le hp0).2 (by simpa [Nat.mul_comm,←hj] using hh.2)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0,hjM⟩,by rwa [←hj]⟩,hj.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hd⟩)
    · intro hn
      rcases Finset.mem_union.mp hn with h|h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hj).2
  have hdj:Disjoint T (J.image (fun j=>p*j)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hn).2 (dvd_mul_right p j)
  have hsum:∑ n∈J.image (fun j=>p*j),D/n=w*(∑ j∈J,C/j):=by
    rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hp0 h),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hja: p*j∈A:=(Finset.mem_filter.mp hj).2
    have hj0:0<j:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hd:p*j∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA _ hja))
    have hc:=Nat.div_mul_cancel (hcof j hja)
    apply Nat.eq_of_mul_eq_mul_right (mul_pos hp0 hj0)
    rw [Nat.div_mul_cancel hd,←hw]
    calc
      w*(p*C)=w*(p*((C/j)*j)):=by rw [hc]
      _=w*(C/j)*(p*j):=by ring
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
  have hjM:j≤M/p:=(Nat.le_div_iff_mul_le hp0).2 (by simpa [Nat.mul_comm,←hj] using hh.2)
  have hjmem:j∈J:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0,hjM⟩,by rwa [←hj]⟩
  have hjd:j∣C:=hcof j (by rwa [←hj])
  have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC hjd) hj0
  have hle:C/j≤∑ j∈J,C/j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hjmem
  omega

#print axioms xing_short_row_general
end Erdos287
