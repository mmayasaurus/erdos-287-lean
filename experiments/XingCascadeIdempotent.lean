import XingShortRowsDisjoint
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
open scoped BigOperators

/-- All short maximal rows are mutually disjoint, so the omission-only
cascade is idempotent at the separated scale. Proof uses the surviving
site itself to show that no other row could have been deleted. -/
theorem xing_short_cascade_idempotent (U:Finset ℕ) (M Y J:ℕ)
    (hM:0<M) (hscale:(J+1)^2≤M)
    (hU:∀ n∈U,0<n∧n≤M) :
    xingCascadeStep (xingCascadeStep U M Y J) M Y J=xingCascadeStep U M Y J := by
  let V:=xingCascadeStep U M Y J
  apply Finset.Subset.antisymm (xing_cascade_step_shrinks V M Y J)
  intro n hn
  refine Finset.mem_filter.mpr ⟨hn,?_⟩
  rintro ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hsmall,hd⟩
  have hRow:∀ j:ℕ,p^e*j∈U→p^e*j∈V:=by
    intro j hjU
    by_contra hnot
    have hbad:∃ q f L:ℕ,q.Prime∧0<f∧Y<q^f∧q^f≤M∧0<L∧L≤J∧M/q^f≤L∧L<q∧
      (∑ i∈(Finset.Icc 1 L).filter (fun i=>q^f*i∈U),Nat.lcmUpto L/i)<q∧q^f∣p^e*j:=by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hjU,h⟩)
    obtain ⟨q,f,L,hq,hf,hqy,hqm,hL,hLJ,hQ,hLq,hs,hdiv⟩:=hbad
    have hpq:p=q:=by
      by_contra! hne
      exact xing_short_rows_disjoint M J p q e f hp hq hne hM hscale (hj.trans hKJ) (hQ.trans hLJ)
        _ (hU _ hjU).1 (hU _ hjU).2 ⟨dvd_mul_right _ _,hdiv⟩
    subst q
    have hlog:Nat.log p M=e:=by
      apply Nat.log_eq_of_pow_le_of_lt_pow hm
      have hh:M/p^e<p:=hj.trans_lt hjp
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp hh |>.trans_le (by rw [Nat.mul_comm])
    have hlog':Nat.log p M=f:=by
      apply Nat.log_eq_of_pow_le_of_lt_pow hqm
      have hh:M/p^f<p:=hQ.trans_lt hLq
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos f)).mp hh |>.trans_le (by rw [Nat.mul_comm])
    have hef:e=f:=hlog.symm.trans hlog'
    rw [←hef] at hQ hs hdiv
    exact (Finset.mem_filter.mp hn).2 ⟨p,e,L,hp,he,hy,hm,hL,hLJ,hQ,hLq,hs,hd⟩
  have heq:(Finset.Icc 1 K).filter (fun j=>p^e*j∈V)=(Finset.Icc 1 K).filter (fun j=>p^e*j∈U):=by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hi,hv⟩=>⟨hi,(Finset.mem_filter.mp hv).1⟩,fun ⟨hi,hu⟩=>⟨hi,hRow j hu⟩⟩
  rw [heq] at hsmall
  exact (Finset.mem_filter.mp hn).2 ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hsmall,hd⟩

#print axioms xing_short_cascade_idempotent
end Erdos287
