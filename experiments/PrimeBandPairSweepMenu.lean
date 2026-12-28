import GlobalPairRepairMenu
import ThresholdSweepTarget
import PrimePowerBandOrder
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1200000
/-- Ordered prime-power layers can be cleared by bounded-gap
protected pair switches. The baseline passes the high quotient,
and each later switch has valuation below every earlier layer. -/
theorem prime_band_pair_sweep_menu (n a M B C K:ℕ) (A P:Finset ℕ)
    (E:Fin n → Finset (ℕ×ℕ)) (p j:Fin n → ℕ)
    (ha:0<a)(hM:0<M)(hB:B≤M)(hCB:C≤B)
    (hA:A⊆Finset.Icc a M)(hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M)(hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hE:∀ v∈Finset.univ.biUnion E,v.1∈safeEvenReserve P A a M∧v.2∈safeEvenReserve P A a M∧v.1<v.2∧v.2-v.1<K)
    (hdis:(↑(Finset.univ.biUnion E):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)))
    (hrowdis:∀ i k,i≠k → Disjoint (E i) (E k))
    (hp:∀ i,(p i).Prime)(hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (hband:∀ i,C < p i^j i∧p i^j i≤B)
    (hcover:∀ r k:ℕ,r.Prime → 0<k → C < r^k → r^k≤B → ∃ i,p i=r∧j i=k)
    (horder:∀ i k:Fin n,i < k → p k^j k < p i^j i)
    (hval:∀ i k,i < k → ∀ v∈E k,v.1.factorization (p i)<j i∧v.2.factorization (p i)<j i)
    (hdiv:∀ i,∀ v∈E i,(↑(p i^(Nat.log (p i) M-j i):ℕ):ℤ)∣
      ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))
    (hfull:∀ i,∀ t:ZMod (p i),∃ F⊆E i,∑ v∈F,(↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p i^(Nat.log (p i) M-j i):ℕ)):ZMod (p i))=t):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto C∣∑ x∈S,Nat.lcmUpto M/x)∧
      S.card+(Finset.univ.biUnion E).card=A.card∧
      0≤(∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2)-(∑ x∈S,(1:ℚ)/x)∧
      (∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2)-(∑ x∈S,(1:ℚ)/x)
        ≤((Finset.univ.biUnion E).card:ℚ)*K/(a:ℚ)^2 := by
  let D:=Nat.lcmUpto M/Nat.lcmUpto B
  let U:=Finset.univ.biUnion E
  let b:=fun i=>p i^(Nat.log (p i) M-j i)
  let w:=fun x:ℕ=>((Nat.lcmUpto M/x:ℕ):ℤ)
  have hb:∀ i,0<b i:=fun i=>pow_pos (hp i).pos _
  have hsites:∀ v∈U,0<v.1∧v.1≤M∧0<v.2∧v.2≤M:=by
    intro v hv
    have h1:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (hE v hv).1).1)
    have h2:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (hE v hv).2.1).1)
    exact ⟨ha.trans_le h1.1,h1.2,ha.trans_le h2.1,h2.2⟩
  have hweight:∀ x∈P,0<x → D∣Nat.lcmUpto M/x:=by
    intro x hx hx0
    apply threshold_lcm_preserved M B x hB ⟨hx0,(Finset.mem_Icc.mp (hP hx)).2⟩
    exact hsmooth x hx
  have hW:∀ v∈U,(D:ℤ)∣w v.1∧(D:ℤ)∣w v.2:=by
    intro v hv
    exact ⟨by dsimp [w]; exact_mod_cast hweight v.1 (Finset.mem_filter.mp (hE v hv).1).1 (hsites v hv).1,
      by dsimp [w]; exact_mod_cast hweight v.2 (Finset.mem_filter.mp (hE v hv).2.1).1 (hsites v hv).2.2.1⟩
  have hinit:(D:ℤ)∣(∑ x∈A,w x)-(∑ v∈U,w v.2):=by
    apply dvd_sub
    · dsimp [D,w];exact_mod_cast hpass
    · exact Finset.dvd_sum (fun v hv=>(hW v hv).2)
  have hpres:∀ i,∀ v∈E i,(D:ℤ)∣w v.1-w v.2:=by
    intro i v hv
    have hh:=hW v (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩)
    exact dvd_sub hh.1 hh.2
  have htri:∀ i k,i < k → ∀ v∈E k,((b i*p i:ℕ):ℤ)∣w v.1-w v.2:=by
    intro i k hik v hv
    have hh:=hsites v (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hv⟩)
    have hval':=hval i k hik v hv
    have hd:=pair_difference_preserves M (p i) (j i-1) v.1 v.2 (hp i) ⟨hh.1,hh.2.1⟩ ⟨hh.2.2.1,hh.2.2.2⟩ (by omega) (by omega)
    have he:p i^(Nat.log (p i) M-(j i-1))=b i*p i:=by
      dsimp [b];rw [←pow_succ];congr 1;have :=(hj i);omega
    rw [←he]
    exact hd
  have hprefix:∀ i:Fin n,b i∣D∨∃ k:Fin n,k < i∧p k=p i∧j k=j i+1:=by
    intro i
    by_cases hnext:B<p i^(j i+1)
    · exact Or.inl (threshold_prefix_automatic M B (p i) (j i) hB (hp i) (hj i).1 (hband i).2 hnext)
    · have hgt:p i^j i<p i^(j i+1):=Nat.pow_lt_pow_right (hp i).one_lt (by omega)
      obtain ⟨k,hpk,hjk⟩:=hcover (p i) (j i+1) (hp i) (by omega) ((hband i).1.trans hgt) (by omega)
      refine Or.inr ⟨k,?_,hpk,hjk⟩
      by_contra! hki
      rcases lt_or_eq_of_le hki with h|h
      · have hh:=horder i k h
        rw [hpk,hjk] at hh
        omega
      · subst k;omega
  have hprior:∀ i:Fin n,∀ x:ℤ,(D:ℤ)∣x → (∀ k:Fin n,k < i → ((b k*p k:ℕ):ℤ)∣x) → (b i:ℤ)∣x:=by
    intro i x hd hprev
    rcases hprefix i with h|⟨k,hki,hpk,hjk⟩
    · exact dvd_trans (by exact_mod_cast h) hd
    · have he:b k*p k=b i:=by
        dsimp [b];rw [←pow_succ,hpk,hjk];congr 1
        have h:= (hj k).2
        rw [hpk,hjk] at h
        omega
      simpa [he] using hprev k hki
  obtain ⟨S,hS,hg',hp',hD',hrows,hcount,hl,hu⟩:=global_pair_repair_menu n a M B K D A P E b p w hB ha hM (threshold_lcm_divisor_pos M B hB) hA hg hP hpar hsmooth hpass hE hdis hrowdis hb hp hinit hpres htri hdiv hprior hfull
  have hbandpass:∀ r k:ℕ,r.Prime → 0<k → C < r^k → r^k≤B → r^(Nat.log r M-k+1)∣∑ x∈S,Nat.lcmUpto M/x:=by
    intro r k hr hk hC hB'
    obtain ⟨i,hi,hj'⟩:=hcover r k hr hk hC hB'
    have he:r^(Nat.log r M-k+1)=b i*p i:=by dsimp [b];rw [←pow_succ,hi,hj']
    rw [he]
    have hh:=hrows i;dsimp [w] at hh;exact_mod_cast hh
  exact ⟨S,hS,hg',threshold_band_divisibility M B C _ hB hCB hp' hbandpass,hcount,hl,hu⟩
#print axioms prime_band_pair_sweep_menu
end Erdos287
