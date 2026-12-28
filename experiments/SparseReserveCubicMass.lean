import SparseReserveFreeAndPairSupported
import PairSubsetMassNear
import SecondOrderSafeChoice
open scoped BigOperators
namespace Erdos287
def secondVertices (G:Finset (ℕ×ℕ)) (d:ℕ):Finset ℕ:=G.biUnion (fun q=>{q.1,q.1+d,q.2,q.2+d})
def secondWeight (d:ℕ) (q:ℕ×ℕ):ℚ:=((1:ℚ)/q.1-1/(q.1+d:ℕ))-(1/q.2-1/(q.2+d:ℕ))
def secondBase (d:ℕ) (G:Finset (ℕ×ℕ)):ℚ:=∑ q∈G,((1:ℚ)/(q.1+d:ℕ)+1/q.2)

/-- Three independently supported stages: coarse single omissions,
first differences, then crossed-pair second differences. -/
theorem safe_three_stage_mass (A P:Finset ℕ) (E G:Finset (ℕ×ℕ)) (C:Finset ℕ) (M B a r K d:ℕ) (z e:ℚ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hr:0<r) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hE:∀ w∈E,w.1∈safeEvenReserve P A a M∧w.2∈safeEvenReserve P A a M∧w.1+r≤w.2∧w.2-w.1<K)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ)))
    (hC:C⊆safeEvenReserve P A a M) (hCd:Disjoint C (pairVertices E))
    (hG:∀ q∈G,q.1∈safeEvenReserve P A a M∧q.1+d∈safeEvenReserve P A a M∧q.2∈safeEvenReserve P A a M∧q.2+d∈safeEvenReserve P A a M)
    (hneq:∀ q∈G,q.1+d≠q.2∧q.1≠q.2+d)
    (hGdis:(↑G:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.1+d,q.2,q.2+d}:Finset ℕ)))
    (hsep:Disjoint (C∪pairVertices E) (secondVertices G d))
    (hlo:0≤(∑ x∈A,(1:ℚ)/x)-(∑ w∈E,(1:ℚ)/w.2)-(z+secondBase d G))
    (hhi:(∑ x∈A,(1:ℚ)/x)-(∑ w∈E,(1:ℚ)/w.2)-(z+secondBase d G)≤∑ x∈C,(1:ℚ)/x)
    (hcap:1/(a:ℚ)≤(E.card:ℚ)*r/(M:ℚ)^2)
    (he:0≤e) (hw:∀ q∈G,0≤secondWeight d q∧secondWeight d q≤e)
    (hcap2:(K:ℚ)/(a:ℚ)^2≤∑ q∈G,secondWeight d q):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈S,Nat.lcmUpto M/x)∧
      0≤(∑ x∈S,(1:ℚ)/x)-z∧(∑ x∈S,(1:ℚ)/x)-z≤e := by
  classical
  obtain ⟨A',hA',hg',hp',hsupp,hl,hh⟩:=safe_two_stage_mass_supported A P E C M B a r K (z+secondBase d G) hB ha hM hr hA hg hP hpar hsmooth hpass hE hdis hC hCd hlo hhi hcap
  have hEP:pairVertices E⊆P:=by
    intro x hx
    obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨h1,h2,_,_⟩:=hE q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hCp:C⊆P:=fun x hx=>(Finset.mem_filter.mp (hC hx)).1
  have hdelPar:∀ x∈A\A', x%2=0:=by
    intro x hx
    rcases Finset.mem_union.mp (hsupp hx) with h|h
    · exact hpar x (hCp h)
    · exact hpar x (hEP h)
  have hpres:∀ x∈safeEvenReserve P A a M,x∈secondVertices G d→x∈safeEvenReserve P A' a M:=by
    intro x hx hv
    obtain ⟨hp,hal,hml,hxA,hxl,hxr⟩:=Finset.mem_filter.mp hx
    have hxp:=hpar x hp
    have hmem:x∈A':=by
      by_contra hn
      exact Finset.disjoint_left.mp hsep (hsupp (Finset.mem_sdiff.mpr ⟨hxA,hn⟩)) hv
    have hl':x-1∈A':=by
      by_contra hn
      have h:=hdelPar _ (Finset.mem_sdiff.mpr ⟨hxl,hn⟩)
      omega
    have hr':x+1∈A':=by
      by_contra hn
      have h:=hdelPar _ (Finset.mem_sdiff.mpr ⟨hxr,hn⟩)
      omega
    exact Finset.mem_filter.mpr ⟨hp,hal,hml,hmem,hl',hr'⟩
  have hG':∀ q∈G,q.1∈safeEvenReserve P A' a M∧q.1+d∈safeEvenReserve P A' a M∧q.2∈safeEvenReserve P A' a M∧q.2+d∈safeEvenReserve P A' a M:=by
    intro q hq
    obtain ⟨h1,h2,h3,h4⟩:=hG q hq
    exact ⟨hpres _ h1 (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩),
      hpres _ h2 (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩),
      hpres _ h3 (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩),
      hpres _ h4 (Finset.mem_biUnion.mpr ⟨q,hq,by simp⟩)⟩
  let T:ℚ:=(∑ x∈A',(1:ℚ)/x)-z-secondBase d G
  have ht0:0≤T:=by dsimp [T];linarith
  have ht1:T≤∑ q∈G,secondWeight d q:=by
    apply le_trans _ hcap2
    dsimp [T];linarith
  obtain ⟨F,hF,hfl,hfh⟩:=pair_subset_mass_near G (secondWeight d) T e he ht0 hw ht1
  obtain ⟨S,hS,hg'',hp'',hMass⟩:=second_order_safe_choice A' P G F M B a d hB ha (hA'.trans hA) hg' hP hpar hsmooth hp' hG' hneq hGdis hF
  refine ⟨S,hS.trans hA',hg'',hp'',?_,?_⟩ <;> rw [hMass] <;> dsimp [T,secondBase,secondWeight] at hfl hfh <;> linarith
#print axioms safe_three_stage_mass
end Erdos287
