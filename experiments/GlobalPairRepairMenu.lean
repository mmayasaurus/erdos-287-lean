import PrefixInitializedPairSweep
import PairRepairNestedDigitMass
open scoped BigOperators
namespace Erdos287
/-- All pairs are independent across all digit layers. Starting
from the common upper-endpoint baseline, a triangular sweep
repairs every prescribed digit and bounds the total mass cost. -/
theorem global_pair_repair_menu (n a M B K D:ℕ) (A P:Finset ℕ)
    (E:Fin n→Finset (ℕ×ℕ)) (b q:Fin n→ℕ) (w:ℕ→ℤ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hD:0<D)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hE:∀ v∈Finset.univ.biUnion E,v.1∈safeEvenReserve P A a M∧v.2∈safeEvenReserve P A a M∧v.1<v.2∧v.2-v.1<K)
    (hdis:(↑(Finset.univ.biUnion E):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)))
    (hrowdis:∀ i j,i≠j→Disjoint (E i) (E j))
    (hb:∀ i,0<b i) (hq:∀ i,(q i).Prime)
    (hinit:(D:ℤ)∣(∑ x∈A,w x)-(∑ v∈Finset.univ.biUnion E,w v.2))
    (hpres:∀ i,∀ v∈E i,(D:ℤ)∣w v.1-w v.2)
    (htri:∀ i j,i<j→∀ v∈E j,((b i*q i:ℕ):ℤ)∣w v.1-w v.2)
    (hlayer:∀ i,∀ v∈E i,(b i:ℤ)∣w v.1-w v.2)
    (hprior:∀ i:Fin n,∀ x:ℤ,(D:ℤ)∣x→(∀ j:Fin n,j < i →((b j*q j:ℕ):ℤ)∣x)→(b i:ℤ)∣x)
    (hfull:∀ i,∀ t:ZMod (q i),∃ F⊆E i,∑ v∈F,(↑((w v.1-w v.2)/(b i:ℤ)):ZMod (q i))=t):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈S,Nat.lcmUpto M/x)∧
      (D:ℤ)∣∑ x∈S,w x ∧
      (∀ i,((b i*q i:ℕ):ℤ)∣∑ x∈S,w x) ∧
      S.card+(Finset.univ.biUnion E).card=A.card ∧
      0≤(∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2)-(∑ x∈S,(1:ℚ)/x) ∧
      (∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2)-(∑ x∈S,(1:ℚ)/x)
        ≤((Finset.univ.biUnion E).card:ℚ)*K/(a:ℚ)^2 := by
  classical
  let U:=Finset.univ.biUnion E
  let N:ℤ:=(∑ x∈A,w x)-(∑ v∈U,w v.2)
  let z:ℕ×ℕ→ℤ:=fun v=>-(w v.1-w v.2)
  have hf:∀ i,∀ t:ZMod (q i),∃ S⊆E i,∑ v∈S,(↑(z v/(b i:ℤ)):ZMod (q i))=t:=by
    intro i t
    obtain ⟨F,hF,ht⟩:=hfull i (-t)
    refine ⟨F,hF,?_⟩
    have he:∀ v∈F,(↑(z v/(b i:ℤ)):ZMod (q i))=-(↑((w v.1-w v.2)/(b i:ℤ)):ZMod (q i)):=by
      intro v hv
      dsimp [z]
      rw [Int.neg_ediv_of_dvd (hlayer i v (hF hv)),Int.cast_neg]
    rw [Finset.sum_congr rfl he,Finset.sum_neg_distrib,ht,neg_neg]
  obtain ⟨F,hF,hpassD,hpassQ⟩:=initialized_nested_pair_selection n E z N b q D hD hinit hrowdis hb (fun i=>(hq i).pos)
    (fun i v hv=>by dsimp [z];exact dvd_neg.mpr (hpres i v hv))
    (fun i j hij v hv=>by dsimp [z];exact dvd_neg.mpr (htri i j hij v hv))
    (fun i v hv=>by dsimp [z];exact dvd_neg.mpr (hlayer i v hv)) hprior hf
  obtain ⟨S,hS,hg',hp',_,he⟩:=safe_pair_choice_arithmetic A P U F M B a hB ha hA hg hP hpar hsmooth hpass
    (fun v hv=>⟨(hE v hv).1,(hE v hv).2.1⟩) hdis hF
  have hmod:∑ x∈S,w x=N+∑ v∈F,z v:=by
    rw [he ℤ w]
    dsimp [N,z]
    rw [Finset.sum_neg_distrib]
    abel
  have hcount:S.card+U.card=A.card:=by
    have hh:=he ℤ (fun _=>1)
    simp at hh
    omega
  have hm:=he ℚ (fun x=>(1:ℚ)/x)
  have hbounds:∀ v∈U,0≤(1:ℚ)/v.1-1/v.2∧(1:ℚ)/v.1-1/v.2≤(K:ℚ)/(a:ℚ)^2:=by
    intro v hv
    obtain ⟨h1,h2,hlt,hK⟩:=hE v hv
    have hx:a≤v.1:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h1).1)).1
    have hy:v.2≤M:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h2).1)).2
    have hh:=pair_mass_difference_bounds a M 1 K v.1 v.2 ha hM hx hy (by decide) (by omega) hK
    exact ⟨(by positivity : 0≤(1:ℚ)/(M:ℚ)^2).trans hh.1,hh.2⟩
  have hl:0≤∑ v∈F,((1:ℚ)/v.1-1/v.2):=Finset.sum_nonneg (fun v hv=>(hbounds v (hF hv)).1)
  have hu:∑ v∈F,((1:ℚ)/v.1-1/v.2)≤(U.card:ℚ)*K/(a:ℚ)^2:=by
    calc
      _≤∑ v∈U,((1:ℚ)/v.1-1/v.2):=Finset.sum_le_sum_of_subset_of_nonneg hF (fun v hv _=>(hbounds v hv).1)
      _≤∑ _v∈U,(K:ℚ)/(a:ℚ)^2:=Finset.sum_le_sum (fun v hv=>(hbounds v hv).2)
      _=_:=by simp [mul_div_assoc]
  exact ⟨S,hS,hg',hp',by rwa [hmod],fun i=>by rw [hmod];exact hpassQ i,hcount,by linarith,by linarith⟩
#print axioms global_pair_repair_menu
end Erdos287
