import CompactPrimePole
open scoped BigOperators
namespace Erdos287.CompactPole

/-- A nonzero numerator smaller than p cannot cancel any of a p-power. -/
theorem power_pole_small_numerator (p e N C:ℕ) (hp:p.Prime)
    (hN:0<N) (hsmall:N<p) (hC:0<C) :
    p^e∣((N:ℚ)/(p^e*C:ℕ)).den := by
  let x:ℚ:=(N:ℚ)/(p^e*C:ℕ)
  let A:=p^e*C
  have hA:0<A:=Nat.mul_pos (pow_pos hp.pos _) hC
  have hx:x=(x.num:ℚ)/x.den:=(Rat.num_div_den x).symm
  have hnum:x.num≥0:=Rat.num_nonneg.mpr (by dsimp [x];positivity)
  have hx':(N:ℚ)/A=(x.num.natAbs:ℚ)/x.den:=by
    calc
      _=x:=rfl
      _=(x.num:ℚ)/x.den:=hx
      _=_:=by congr 1; have hh:=congrArg (fun z:ℤ=>(z:ℚ)) (Int.natAbs_of_nonneg hnum).symm; simpa only [Int.cast_natCast] using hh
  have he:N*x.den=x.num.natAbs*A:=by
    exact_mod_cast (div_eq_div_iff (by positivity : (A:ℚ)≠0) (by positivity : (x.den:ℚ)≠0)).mp hx'
  have hd:p^e∣N*x.den:=by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hc:p.Coprime N:=hp.coprime_iff_not_dvd.mpr (fun h=>(not_le_of_gt hsmall) (Nat.le_of_dvd hN h))
  exact (hc.pow_left e).dvd_of_dvd_mul_left hd

/-- The maximal layer of a prime power is forced out unless the
same power divides the target denominator. -/
theorem power_pole_row (J:Finset ℕ) (p e C:ℕ) (y t:ℚ)
    (hp:p.Prime) (hC:0<C) (he:0<e)
    (hJ:∀ j∈J,0<j∧j∣C)
    (hsmall:(∑ j∈J,C/j)<p)
    (hy:¬p^e∣y.den)
    (hs:(∑ j∈J,(1:ℚ)/(p^e*j:ℕ))+y=t)
    (hT:¬p^e∣t.den) : J=∅ := by
  let N:=∑ j∈J,C/j
  have hrow:(∑ j∈J,(1:ℚ)/(p^e*j:ℕ))=(N:ℚ)/(p^e*C:ℕ):=by
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have h:=hJ j hj
    have hEq:((C/j:ℕ):ℚ)*(j:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
    have hj0:(j:ℚ)≠0:=by exact_mod_cast h.1.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    nlinarith [hEq]
  have hzero:N=0:=by
    by_contra! hn
    have hd:=power_pole_small_numerator p e N C hp (Nat.pos_of_ne_zero hn) hsmall hC
    have hx:(N:ℚ)/(p^e*C:ℕ)=t-y:=by rw [← hrow];linarith
    rw [hx] at hd
    have hl:=hd.trans (Rat.sub_den_dvd_lcm t y)
    have hf: e≤(Nat.lcm t.den y.den).factorization p:=(hp.pow_dvd_iff_le_factorization (Nat.lcm_pos t.den_pos y.den_pos).ne').mp hl
    rw [Nat.factorization_lcm t.den_pos.ne' y.den_pos.ne'] at hf
    change e≤max (t.den.factorization p) (y.den.factorization p) at hf
    rcases le_max_iff.mp hf with h|h
    · exact hT ((hp.pow_dvd_iff_le_factorization t.den_pos.ne').mpr h)
    · exact hy ((hp.pow_dvd_iff_le_factorization y.den_pos.ne').mpr h)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC (hJ j hj).2) (hJ j hj).1
  have hh:C/j≤N:=Finset.single_le_sum (f:=fun j=>C/j) (fun _ _=>Nat.zero_le _) hj
  omega

theorem actual_power_pole_target (S:Finset ℕ) (M p e m:ℕ)
    (hp:p.Prime) (he:0<e) (hm:M/p^e≤m)
    (hsmall:poleBudget m<p)
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:¬p^e∣(gridMass S).den):
    ∀ n∈S,¬p^e∣n:=by
  classical
  let P:=S.filter (fun n=>p^e∣n)
  let J:=P.image (fun n=>n/p^e)
  let T:=S.filter (fun n=>¬p^e∣n)
  let C:=poleGrid m
  let D:=T.lcm id
  have hJ:J⊆poleCofactors m:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    have hn':=Finset.mem_filter.mp hn
    have hnpos:0<n:=(hS n hn'.1).1
    have hnp:p^e≤n:=Nat.le_of_dvd hnpos hn'.2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hnp (pow_pos hp.pos _),(Nat.div_le_div_right (hS n hn'.1).2).trans hm⟩
  have hC:0<C:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj=>(Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)))
  have hD:0<D:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn=>(hS n (Finset.mem_filter.mp hn).1).1.ne'))
  have hpD:¬p^e∣D:=by
    intro hd
    obtain ⟨n,hn,hpn⟩:=prime_power_lcm_carrier T p e hp he (fun n hn=>(hS n (Finset.mem_filter.mp hn).1).1) (by simpa [D] using hd)
    exact (Finset.mem_filter.mp hn).2 (by simpa using hpn)
  have hJ' :∀ j∈J,0<j∧j∣C:=fun j hj=>⟨(Finset.mem_Icc.mp (hJ hj)).1,Finset.dvd_lcm (hJ hj)⟩
  have hT':∀ n∈T,0<n∧n∣D:=fun n hn=>⟨(hS n (Finset.mem_filter.mp hn).1).1,Finset.dvd_lcm hn⟩
  have hinj:Set.InjOn (fun n:ℕ=>n/p^e) ↑P:=by
    intro n hn k hk he
    have h1:=Nat.div_mul_cancel (Finset.mem_filter.mp (show n∈P from hn)).2
    have h2:=Nat.div_mul_cancel (Finset.mem_filter.mp (show k∈P from hk)).2
    change n/p^e=k/p^e at he
    rw [he] at h1
    exact h1.symm.trans h2
  have hs:(∑ j∈J,(1:ℚ)/(p^e*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=gridMass S:=by
    rw [Finset.sum_image hinj]
    have h: (∑ n∈P,(1:ℚ)/(p^e*(n/p^e):ℕ))=∑ n∈P,(1:ℚ)/n:=by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
    rw [h]
    exact Finset.sum_filter_add_sum_filter_not S (fun n=>p^e∣n) _
  have hsmallJ:(∑ j∈J,C/j)<p:=
    (Finset.sum_le_sum_of_subset hJ).trans_lt hsmall
  have hy:(∑ n∈T,(1:ℚ)/n).den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (hT' n hn).2
  have hz:=power_pole_row J p e C (∑ n∈T,(1:ℚ)/n) (gridMass S) hp hC he hJ' hsmallJ
    (fun h=>hpD (h.trans hy)) hs hgrid
  intro n hn hpn
  have hnp:n∈P:=Finset.mem_filter.mpr ⟨hn,hpn⟩
  have hj:n/p^e∈J:=Finset.mem_image_of_mem _ hnp
  rw [hz] at hj
  exact Finset.notMem_empty _ hj


theorem power_contact_factor (S:Finset ℕ) (a M p q e f x:ℕ)
    (hp:p.Prime) (hq:q.Prime) (he:0<e) (hf:0<f)
    (hbp:poleBudget (M/p^e)<p) (hbq:poleBudget (M/q^f)<q)
    (hS:∀ d∈S,0<d∧d≤M) (hg:∀ x,a≤x→x<M→x∈S∨x+1∈S)
    (hax:a≤x) (hxM:x<M) (hpx:p^e∣x) (hqx:q^f∣x+1) :
    p^e∣(gridMass S).den ∨ q^f∣(gridMass S).den := by
  by_contra! h
  have hpNo:=actual_power_pole_target S M p e (M/p^e) hp he le_rfl hbp hS h.1
  have hqNo:=actual_power_pole_target S M q f (M/q^f) hq hf le_rfl hbq hS h.2
  rcases hg x hax hxM with hx|hx
  · exact hpNo x hx hpx
  · exact hqNo (x+1) hx hqx

#print axioms power_contact_factor
#print axioms actual_power_pole_target
#print axioms power_pole_small_numerator
#print axioms power_pole_row
end Erdos287.CompactPole
