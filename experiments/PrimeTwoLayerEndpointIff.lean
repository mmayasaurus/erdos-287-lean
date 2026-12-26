import PrimeLowerLayerRepair
import ActualFullDyadicRepair
open scoped BigOperators
namespace Erdos287

def primeTopTwoSites (a M p:ℕ):Finset ℕ :=
  (Finset.Icc a M).filter (fun n=>p^(Nat.log p M-1)∣n)

/-- General complement valuation formula for the universal LCM. -/
theorem actual_prime_weight_factorization (M p n:ℕ) (hp:p.Prime) (hn:0<n ∧ n≤M) :
    (Nat.lcmUpto M/n).factorization p+n.factorization p=Nat.log p M := by
  have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
  have hw:0<Nat.lcmUpto M/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
  have h:=congrArg (fun k:ℕ=>k.factorization p) (Nat.div_mul_cancel hd)
  rwa [Nat.factorization_mul hw.ne' hn.1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at h

/-- A site's cleared numerator is divisible by p² if it lies
strictly below the top two valuation layers. -/
theorem below_top_two_weight (M p n:ℕ) (hp:p.Prime) (he:2≤Nat.log p M)
    (hn:0<n ∧ n≤M) (hnot:¬p^(Nat.log p M-1)∣n) :
    p^2∣Nat.lcmUpto M/n := by
  have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
  have hw:0<Nat.lcmUpto M/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
  have hv:=actual_prime_weight_factorization M p n hp hn
  have hlo:n.factorization p<Nat.log p M-1:=by
    by_contra! h
    exact hnot ((hp.pow_dvd_iff_le_factorization hn.1.ne').mpr h)
  exact (hp.pow_dvd_iff_le_factorization hw.ne').mpr (by omega)

/-- For every fixed prime, full prime-adic integrality in a wide
gap-two interval is equivalent to a bounded top-two-layer test.
Only sites at the two highest layers are enumerated. Other sites
can be kept except at most one interior deletion per lower layer. -/
theorem prime_two_layer_endpoint_iff (a M p:ℕ) (hp:p.Prime) (ha:0<a)
    (hwide:2*a<M) (he:2≤Nat.log p M) :
    (∃ A⊆Finset.Icc a M,gapSafe A a M ∧ p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ↔
    (∃ T⊆primeTopTwoSites a M p,
      ({a,M}:Finset ℕ)∩primeTopTwoSites a M p⊆T ∧
      p^2∣∑ n∈T,Nat.lcmUpto M/n) := by
  classical
  let I:=Finset.Icc a M
  let H:=primeTopTwoSites a M p
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  have hHI:H⊆I:=Finset.filter_subset _ _
  have hzero(n:ℕ)(hn:n∈I\H):p^2∣D/n:=by
    obtain ⟨hnI,hnot⟩:=Finset.mem_sdiff.mp hn
    have hh:=Finset.mem_Icc.mp hnI
    exact below_top_two_weight M p n hp he ⟨ha.trans_le hh.1,hh.2⟩
      (fun h=>hnot (Finset.mem_filter.mpr ⟨hnI,h⟩))
  constructor
  · rintro ⟨A,hA,hgap,hdiv⟩
    let T:=A∩H
    have hT:T⊆H:=Finset.inter_subset_right
    have hTA:T⊆A:=Finset.inter_subset_left
    refine ⟨T,hT,?_,?_⟩
    · intro n hn
      obtain ⟨h1,h2⟩:=Finset.mem_inter.mp hn
      have hnA:n∈A:=by simp at h1;rcases h1 with rfl|rfl;exact hgap.1;exact hgap.2.1
      exact Finset.mem_inter.mpr ⟨hnA,h2⟩
    · have h2:p^2∣∑ n∈A,D/n:=dvd_trans (pow_dvd_pow p he) hdiv
      have hz:p^2∣∑ n∈A\T,D/n:=Finset.dvd_sum (fun n hn=>by
        obtain ⟨hnA,hnT⟩:=Finset.mem_sdiff.mp hn
        exact hzero n (Finset.mem_sdiff.mpr ⟨hA hnA,fun h=>hnT (Finset.mem_inter.mpr ⟨hnA,h⟩)⟩))
      have hs:=Finset.sum_sdiff (f:=fun n=>D/n) hTA
      rw [←hs] at h2
      exact (Nat.dvd_add_iff_right hz).mpr h2
  · rintro ⟨T,hT,hend,hpass⟩
    let A:=(I\H)∪T
    have hAI:A⊆I:=Finset.union_subset Finset.sdiff_subset (hT.trans hHI)
    have hd:Disjoint (I\H) T:=Finset.disjoint_left.mpr (fun n hn ht=>(Finset.mem_sdiff.mp hn).2 (hT ht))
    have hN:p^2∣∑ n∈A,D/n:=by
      rw [Finset.sum_union hd]
      exact dvd_add (Finset.dvd_sum (fun n hn=>hzero n hn)) hpass
    have hA:∀ n,a<n→n<M→p∣n→n.factorization p+2≤e→n∈A:=by
      intro n hl hu hpd hv
      have hnI:n∈I:=Finset.mem_Icc.mpr ⟨hl.le,hu.le⟩
      have hnH:n∉H:=by
        intro hn
        have hh:= (hp.pow_dvd_iff_le_factorization (show n≠0 by omega)).mp (Finset.mem_filter.mp hn).2
        omega
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI,hnH⟩)
    obtain ⟨S,hSA,hcard,hS,hdiv⟩:=prime_lower_layer_repair a M p hp ha hwide he A hA hN
    have hforce(n:ℕ)(hn:n∈I)(hpd:¬p∣n):n∈A\S:=by
      refine Finset.mem_sdiff.mpr ⟨?_,fun h=>hpd (hS n h).2.2⟩
      apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨hn,?_⟩
      intro hh
      exact hpd (dvd_trans (dvd_pow_self _ (by omega)) (Finset.mem_filter.mp hh).2)
    have hends(n:ℕ)(hn:n=a∨n=M):n∈A\S:=by
      have hnI:n∈I:=Finset.mem_Icc.mpr (by rcases hn with rfl|rfl <;> omega)
      refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
      · by_cases h:n∈H
        · exact Finset.mem_union_right _ (hend (Finset.mem_inter.mpr ⟨by simpa using hn,h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI,h⟩)
      · intro h
        have hh:=hS n h
        omega
    refine ⟨A\S,Finset.sdiff_subset.trans hAI,⟨hends a (Or.inl rfl),hends M (Or.inr rfl),?_⟩,hdiv⟩
    intro n hn hM
    have hnI:n∈I:=Finset.mem_Icc.mpr ⟨hn,hM.le⟩
    have hnI':n+1∈I:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    by_cases h:p∣n
    · right
      apply hforce _ hnI'
      intro h'
      have h1:p∣1:=by simpa using Nat.dvd_sub h' h
      exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) h1)
    · exact Or.inl (hforce _ hnI h)
#print axioms actual_prime_weight_factorization
#print axioms below_top_two_weight
#print axioms prime_two_layer_endpoint_iff
end Erdos287
