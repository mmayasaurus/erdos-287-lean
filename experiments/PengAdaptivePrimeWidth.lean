import PengMultiModWidthRefined
namespace Erdos287
open scoped BigOperators
/-- Refine a residue class only down the zero branch, and choose the
next modulus freely. This is a mixed-radix generalization of the
dyadic argument. Each nonzero branch is independent in the graph. -/
theorem peng_mixed_radix_width (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (qs:List ℕ) (hqs:∀ q∈qs,0<q)
    (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤(qs.foldl (fun (v:ℕ×ℕ) q=>(v.1*q,v.2+(q-1)*r)) (1,0)).2+
      (A.filter (fun a=>qs.prod∣u+a)).card := by
  -- use a general prefix invariant and partition each divisible tail
  have hstep (P q:ℕ) (hP:0<P) (hq:0<q):
      (A.filter (fun a=>P∣u+a)).card≤
      (A.filter (fun a=>P*q∣u+a)).card+(q-1)*r := by
    classical
    let B:=A.filter (fun a=>P∣u+a)
    let f:=fun a:ℕ=>(u+a)/P%q
    have hf:∀ a∈B,f a∈Finset.range q:=by intro a ha;exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    have heq:∑ c∈Finset.range q,(B.filter (fun a=>f a=c)).card=B.card:=by
      simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _=> (1:ℕ)))
    have hsplit:Finset.range q=insert 0 (Finset.Ico 1 q):=by
      ext c
      simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [hsplit,Finset.sum_insert (by simp)] at heq
    have hclass (c:ℕ) (hc:c∈Finset.Ico 1 q):(B.filter (fun a=>f a=c)).card≤r:=by
      let C:=B.filter (fun a=>f a=c)
      have hsub:C⊆A:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      apply hcap C hsub
      intro a ha b hb hne he
      have haP:P∣u+a:=(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hbP:P∣u+b:=(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have haeq:u+a=P*((u+a)/P):=by rw [mul_comm,Nat.div_mul_cancel haP]
      have hbeq:u+b=P*((u+b)/P):=by rw [mul_comm,Nat.div_mul_cancel hbP]
      have hfa:f a=c:=(Finset.mem_filter.mp ha).2
      have hfb:f b=c:=(Finset.mem_filter.mp hb).2
      have hab:(u+a)/P≡(u+b)/P [MOD q]:=hfa.trans hfb.symm
      have hmod:u+a≡u+b [MOD P*q]:=by
        rw [haeq,hbeq]
        change (P*((u+a)/P))%(P*q)=(P*((u+b)/P))%(P*q)
        rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
        exact congrArg (P*·) hab
      have hmod':a≡b [MOD P*q]:=Nat.ModEq.add_left_cancel' u hmod
      have hc0:c≠0:=by have hh:=(Finset.mem_Ico.mp hc).1;omega
      rcases lt_or_gt_of_ne hne with h|h
      · have hd: P*q∣b-a:=(Nat.modEq_iff_dvd' h.le).mp hmod'
        have hda: P*q∣u+a:=hd.trans (hdiv a (hsub ha) b (hsub hb) h he)
        have hqD:q∣(u+a)/P:=by
          rw [haeq] at hda
          exact Nat.dvd_of_mul_dvd_mul_left hP hda
        exact hc0 (hfa.symm.trans (Nat.mod_eq_zero_of_dvd hqD))
      · have hd: P*q∣a-b:=(Nat.modEq_iff_dvd' h.le).mp hmod'.symm
        have hdb: P*q∣u+b:=hd.trans (hdiv b (hsub hb) a (hsub ha) h (hsym a (hsub ha) b (hsub hb) he))
        have hqD:q∣(u+b)/P:=by
          rw [hbeq] at hdb
          exact Nat.dvd_of_mul_dvd_mul_left hP hdb
        exact hc0 (hfb.symm.trans (Nat.mod_eq_zero_of_dvd hqD))
    have hnon:∑ c∈Finset.Ico 1 q,(B.filter (fun a=>f a=c)).card≤(q-1)*r:=by
      calc
        _≤∑ c∈Finset.Ico 1 q,r:=Finset.sum_le_sum hclass
        _=(q-1)*r:=by simp [Nat.card_Ico]
    have hzero:B.filter (fun a=>f a=0)=A.filter (fun a=>P*q∣u+a):=by
      ext a
      simp only [B,f,Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha,hPda⟩,hz⟩
        refine ⟨ha,?_⟩
        have hd:q∣(u+a)/P:=Nat.dvd_of_mod_eq_zero hz
        conv_rhs => rw [← Nat.div_mul_cancel hPda,mul_comm]
        exact Nat.mul_dvd_mul_left P hd
      · rintro ⟨ha,hd⟩
        have hPda:P∣u+a:=(dvd_mul_right P q).trans hd
        refine ⟨⟨ha,hPda⟩,Nat.mod_eq_zero_of_dvd ?_⟩
        conv at hd => rhs; rw [←Nat.div_mul_cancel hPda,mul_comm]
        exact Nat.dvd_of_mul_dvd_mul_left hP hd
    rw [hzero] at heq
    change B.card≤(A.filter (fun a=>P*q∣u+a)).card+(q-1)*r
    omega
  -- simplify the fold to a sum using induction
  have hwalk (ls:List ℕ) (P cost:ℕ) (hP:0<P) (hls:∀ q∈ls,0<q):
      (A.filter (fun a=>P∣u+a)).card+cost≤
      (ls.foldl (fun (v:ℕ×ℕ) q=>(v.1*q,v.2+(q-1)*r)) (P,cost)).2+
      (A.filter (fun a=>P*ls.prod∣u+a)).card:=by
    induction ls generalizing P cost with
    |nil => simp [Nat.add_comm]
    |cons q qs ih =>
      have hq:=hls q (by simp)
      have hpq:=Nat.mul_pos hP hq
      have h1:=hstep P q hP hq
      have h2:=ih (P*q) (cost+(q-1)*r) hpq (fun q hq'=>hls q (by simp [hq']))
      simp only [List.foldl_cons,List.prod_cons,←Nat.mul_assoc]
      omega
  have h:=hwalk qs 1 0 (by decide) hqs
  simpa using h
#print axioms peng_mixed_radix_width
end Erdos287
