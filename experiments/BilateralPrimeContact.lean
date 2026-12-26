import OneSidedLogThreshold
open scoped BigOperators
namespace Erdos287

/-- The upper-half prime can be paired with its predecessor as
well as its successor. This is the matching arithmetic theorem
for the other orientation. -/
theorem predecessor_prime_contact (A:Finset ℕ) (a M p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpa:a<p) (hpM:p≤M) (hpHalf:M<2*p)
    (hqM:q≤M) (hqh:M<q*q) (hqd:q∣p-1)
    (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hsmall:∑ c∈Finset.Icc 1 (M/q),Nat.lcmUpto (M/q)/c<q)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0) : False := by
  have hA':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  have hpp:M<p*p:=by nlinarith [hp.two_le]
  letI:Fact p.Prime:=⟨hp⟩
  have hpool:ordinaryRowCofactors A p⊆({1}:Finset ℕ):=by
    intro c hc
    have hh:=ordinary_row_cofactor_bounds A M p hp hpp hA' c hc
    have hdiv:M/p≤1:=by
      by_contra! h
      have he:=Nat.mul_le_mul_left p (show 2≤M/p by omega)
      have hh:=Nat.div_mul_le_self M p
      rw [Nat.mul_comm p (M/p)] at he
      omega
    simp
    omega
  have hnotp:p∉A:=by
    intro hn
    exact (small_actual_row_omitted A {1} M p 1 hpM hpp hA' hpool (by decide) (by simp)
      (by simpa using hp.one_lt) hppass p hn) (dvd_refl _)
  letI:Fact q.Prime:=⟨hq⟩
  have hpoolq:ordinaryRowCofactors A q⊆Finset.Icc 1 (M/q):=by
    intro c hc
    have hh:=ordinary_row_cofactor_bounds A M q hq hqh hA' c hc
    exact Finset.mem_Icc.mpr ⟨by omega,hh.2.1⟩
  have hnotq:p-1∉A:=by
    intro hn
    exact (small_actual_row_omitted A _ M q (Nat.lcmUpto (M/q)) hqM hqh hA' hpoolq
      (Nat.lcmUpto_pos _) (fun c hc=>Finset.dvd_lcm hc) hsmall hqpass _ hn) hqd
  have hh:=hg.2.2 (p-1) (by omega) (by omega)
  have he:p-1+1=p:=by omega
  rw [he] at hh
  exact hh.elim hnotq hnotp

theorem bilateral_log_contact (A:Finset ℕ) (a M p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpHalf:M<2*p)
    (hqM:q≤M) (hqh:M<q*q)
    (hcontact:(a≤p ∧ p<M ∧ q∣p+1) ∨ (a<p ∧ p≤M ∧ q∣p-1))
    (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hlog:(Real.log 4+4)*(M/q:ℕ)+Real.log (M/q:ℕ)<Real.log q)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0) : False := by
  rcases hcontact with ⟨hpa,hpM,hqd⟩|⟨hpa,hpM,hqd⟩
  · exact one_sided_log_contact A a M p q hp hq hpa hpM hpHalf hqM hqh hqd ha hA hg hlog hppass hqpass
  · exact predecessor_prime_contact A a M p q hp hq hpa hpM hpHalf hqM hqh hqd ha hA hg
      (short_row_log_bound (M/q) q (Nat.div_pos hqM hq.pos) hlog) hppass hqpass
#print axioms predecessor_prime_contact
#print axioms bilateral_log_contact
end Erdos287
