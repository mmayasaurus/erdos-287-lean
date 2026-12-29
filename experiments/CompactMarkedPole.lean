import CompactExactPowerPole
open scoped BigOperators
namespace Erdos287.CompactPole
theorem power_pole_row_marked (J:Finset ℕ) (p e C:ℕ) (y t:ℚ)
    (hp:p.Prime) (hC:0<C) (he:0<e)
    (hJ:∀ j∈J,0<j∧j∣C)
    (k:ℕ) (hcheck:k∈J→¬p∣(∑ j∈J,C/j))
    (hy:¬p^e∣y.den)
    (hs:(∑ j∈J,(1:ℚ)/(p^e*j:ℕ))+y=t)
    (hT:¬p^e∣t.den) : k∉J := by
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
  intro hn
  have hd:=power_pole_coprime_numerator p e N C hp (hcheck hn) hC
  have hx:(N:ℚ)/(p^e*C:ℕ)=t-y:=by rw [← hrow];linarith
  rw [hx] at hd
  have hl:=hd.trans (Rat.sub_den_dvd_lcm t y)
  have hf: e≤(Nat.lcm t.den y.den).factorization p:=(hp.pow_dvd_iff_le_factorization (Nat.lcm_pos t.den_pos y.den_pos).ne').mp hl
  rw [Nat.factorization_lcm t.den_pos.ne' y.den_pos.ne'] at hf
  change e≤max (t.den.factorization p) (y.den.factorization p) at hf
  rcases le_max_iff.mp hf with h|h
  · exact hT ((hp.pow_dvd_iff_le_factorization t.den_pos.ne').mpr h)
  · exact hy ((hp.pow_dvd_iff_le_factorization y.den_pos.ne').mpr h)
theorem actual_power_pole_target_marked (S:Finset ℕ) (a M p e k:ℕ)
    (hp:p.Prime) (he:0<e) (hkp:a≤p^e*k) (hkM:p^e*k≤M)
    (hcheck:∀ J⊆(Finset.Icc ((a+p^e-1)/p^e) (M/p^e)),k∈J→¬p∣(∑ j∈J,(Finset.Icc ((a+p^e-1)/p^e) (M/p^e)).lcm id/j))
    (ha:0<a) (hS:∀ n∈S,a≤n∧n≤M) (hgrid:¬p^e∣(gridMass S).den):
    p^e*k∉S:=by
  classical
  let P:=S.filter (fun n=>p^e∣n)
  let J:=P.image (fun n=>n/p^e)
  let T:=S.filter (fun n=>¬p^e∣n)
  let U:=Finset.Icc ((a+p^e-1)/p^e) (M/p^e)
  let C:=U.lcm id
  let D:=T.lcm id
  have hJ:J⊆U:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    have hn':=Finset.mem_filter.mp hn
    have hnpos:0<n:=ha.trans_le (hS n hn'.1).1
    have hnp:p^e≤n:=Nat.le_of_dvd hnpos hn'.2
    refine Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right (hS n hn'.1).2⟩
    have hd:=Nat.div_mul_cancel hn'.2
    have hp0:0<p^e:=pow_pos hp.pos _
    have hlt:a+p^e-1<(n/p^e+1)*p^e:=by
      rw [Nat.add_mul,one_mul,hd]
      have hlow:= (hS n hn'.1).1
      omega
    have hh:= (Nat.div_lt_iff_lt_mul hp0).mpr hlt
    omega
  have hUpos:∀ j∈U,0<j:=by
    intro j hj
    have hh:1≤(a+p^e-1)/p^e:=by
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
      simp
      omega
    exact hh.trans (Finset.mem_Icc.mp hj).1
  have hC:0<C:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj=>(hUpos j hj).ne'))
  have hD:0<D:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn=>(ha.trans_le (hS n (Finset.mem_filter.mp hn).1).1).ne'))
  have hpD:¬p^e∣D:=by
    intro hd
    obtain ⟨n,hn,hpn⟩:=prime_power_lcm_carrier T p e hp he (fun n hn=>(ha.trans_le (hS n (Finset.mem_filter.mp hn).1).1)) (by simpa [D] using hd)
    exact (Finset.mem_filter.mp hn).2 (by simpa using hpn)
  have hJ' :∀ j∈J,0<j∧j∣C:=fun j hj=>⟨hUpos j (hJ hj),Finset.dvd_lcm (hJ hj)⟩
  have hT':∀ n∈T,0<n∧n∣D:=fun n hn=>⟨ha.trans_le (hS n (Finset.mem_filter.mp hn).1).1,Finset.dvd_lcm hn⟩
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
  have hy:(∑ n∈T,(1:ℚ)/n).den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (hT' n hn).2
  have hz:=power_pole_row_marked J p e C (∑ n∈T,(1:ℚ)/n) (gridMass S) hp hC he hJ' k (hcheck J hJ)
    (fun h=>hpD (h.trans hy)) hs hgrid
  intro hn
  have hmem:p^e*k∈P:=Finset.mem_filter.mpr ⟨hn,dvd_mul_right _ _⟩
  have hj:(p^e*k)/p^e∈J:=Finset.mem_image_of_mem _ hmem
  have heq:p^e*k/p^e=k:=by rw [Nat.mul_comm,Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  exact hz (heq ▸ hj)

#print axioms power_pole_row_marked
#print axioms actual_power_pole_target_marked
def markedPool (a M p e:ℕ):Finset ℕ:=Finset.Icc ((a+p^e-1)/p^e) (M/p^e)
def markedOK (a M p e k:ℕ) : Prop:=
  ∀ J∈(markedPool a M p e).powerset,k∈J→¬p∣(∑ j∈J,(markedPool a M p e).lcm id/j)

instance (a M p e k:ℕ) : Decidable (markedOK a M p e k) := by
  unfold markedOK
  infer_instance

theorem marked_select (S:Finset ℕ) (a M p e k:ℕ)
    (hp:p.Prime) (he:0<e) (ha:0<a) (hkp:a≤p^e*k) (hkM:p^e*k≤M)
    (hS:∀ n∈S,a≤n∧n≤M) (hcheck:markedOK a M p e k)
    (hmem:p^e*k∈S): p^e∣(gridMass S).den := by
  by_contra h
  exact actual_power_pole_target_marked S a M p e k hp he hkp hkM
    (fun J hJ=>hcheck J (Finset.mem_powerset.mpr hJ)) ha hS h hmem

theorem marked_contact (S:Finset ℕ) (a M p q e f k l x:ℕ)
    (hp:p.Prime) (hq:q.Prime) (he:0<e) (hf:0<f) (ha:0<a)
    (hS:∀ n∈S,a≤n∧n≤M) (hg:∀ n,a≤n→n<M→n∈S∨n+1∈S)
    (hax:a≤x) (hxM:x<M) (hx:p^e*k=x) (hy:q^f*l=x+1)
    (hc:markedOK a M p e k) (hd:markedOK a M q f l):
    p^e∣(gridMass S).den ∨ q^f∣(gridMass S).den := by
  rcases hg x hax hxM with h|h
  · exact Or.inl (marked_select S a M p e k hp he ha (by omega) (by omega) hS hc (by rwa [hx]))
  · exact Or.inr (marked_select S a M q f l hq hf ha (by omega) (by omega) hS hd (by rwa [hy]))
#print axioms marked_contact
end Erdos287.CompactPole
