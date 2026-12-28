import PairRepairDigitMass
open scoped BigOperators
namespace Erdos287
/-- A protected pair reserve repairs any prime digit with no
cardinality change relative to the all-upper omission baseline.
The resulting mass stays within K*|E|/a² of that baseline. -/
theorem safe_pair_repair_nested_digit_mass (A P:Finset ℕ) (E:Finset (ℕ×ℕ))
    (M B a p K b:ℕ) (hp:p.Prime) (hb0:0<b) (w:ℕ→ℤ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hE:∀ q∈E,q.1∈safeEvenReserve P A a M∧q.2∈safeEvenReserve P A a M∧q.1<q.2∧q.2-q.1<K)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.2}:Finset ℕ)))
    (hcard:p≤E.card+1)
    (hbase:(b:ℤ)∣(∑ x∈A,w x)-(∑ q∈E,w q.2))
    (hdiv:∀ q∈E,(b:ℤ)∣w q.1-w q.2)
    (hw:∀ q∈E,(↑((w q.1-w q.2)/(b:ℤ)):ZMod p)≠0):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈S,Nat.lcmUpto M/x)∧
      ((b*p:ℕ):ℤ)∣∑ x∈S,w x ∧ S.card+E.card=A.card ∧
      0≤(∑ x∈A,(1:ℚ)/x)-(∑ q∈E,(1:ℚ)/q.2)-(∑ x∈S,(1:ℚ)/x) ∧
      (∑ x∈A,(1:ℚ)/x)-(∑ q∈E,(1:ℚ)/q.2)-(∑ x∈S,(1:ℚ)/x)≤(E.card:ℚ)*K/(a:ℚ)^2 := by
  let N:ℤ:=(∑ x∈A,w x)-(∑ q∈E,w q.2)
  obtain ⟨k,hk⟩:=hbase
  obtain ⟨F,hF,ht⟩:=finite_prime_pair_coverage p hp E
    (fun q=>(↑((w q.1-w q.2)/(b:ℤ)):ZMod p)) hw hcard (k:ZMod p)
  obtain ⟨S,hS,hg',hp',hsupp,he⟩:=safe_pair_choice_arithmetic A P E F M B a hB ha hA hg hP hpar hsmooth hpass
    (fun q hq=>⟨(hE q hq).1,(hE q hq).2.1⟩) hdis hF
  have hmod:=he ℤ w
  have hdiff:∑ q∈F,(w q.1-w q.2)=(b:ℤ)*∑ q∈F,(w q.1-w q.2)/(b:ℤ):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q hq=>(Int.mul_ediv_cancel' (hdiv q (hF hq))).symm)
  have hpass2:((b*p:ℕ):ℤ)∣∑ x∈S,w x:=by
    rw [hmod,hdiff,hk,←mul_sub,Nat.cast_mul]
    apply mul_dvd_mul_left
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ht,sub_self]
  have hcardZ:=he ℤ (fun _=>1)
  have hcount:S.card+E.card=A.card:=by
    simp at hcardZ
    omega
  have hm:=he ℚ (fun x=>(1:ℚ)/x)
  have hb:∀ q∈E,0≤((1:ℚ)/q.1-1/q.2)∧((1:ℚ)/q.1-1/q.2)≤(K:ℚ)/(a:ℚ)^2:=by
    intro q hq
    obtain ⟨h1,h2,hlt,hK⟩:=hE q hq
    have hx: a≤q.1:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h1).1)).1
    have hy: q.2≤M:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h2).1)).2
    have hh:=pair_mass_difference_bounds a M 1 K q.1 q.2 ha hM hx hy (by decide) (by omega) hK
    exact ⟨(by positivity : 0≤(1:ℚ)/(M:ℚ)^2).trans hh.1,hh.2⟩
  have hnon:0≤∑ q∈F,((1:ℚ)/q.1-1/q.2):=Finset.sum_nonneg (fun q hq=>(hb q (hF hq)).1)
  have hub:∑ q∈F,((1:ℚ)/q.1-1/q.2)≤(E.card:ℚ)*K/(a:ℚ)^2:=by
    calc
      _≤∑ q∈E,((1:ℚ)/q.1-1/q.2):=Finset.sum_le_sum_of_subset_of_nonneg hF (fun q hq _=>(hb q hq).1)
      _≤∑ _q∈E,(K:ℚ)/(a:ℚ)^2:=Finset.sum_le_sum (fun q hq=>(hb q hq).2)
      _=_:=by simp [mul_div_assoc]
  exact ⟨S,hS,hg',hp',hpass2,hcount,by linarith,by linarith⟩
#print axioms safe_pair_repair_nested_digit_mass
end Erdos287
