import CompactPacketPole
import CompactMarkedFixture
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pk127 : packetOK 350 1600 127 1 {3,9} := by decide +kernel
theorem pk191 : markedOK 350 1600 191 1 2 := by decide +kernel
theorem pk571 : markedOK 350 1600 571 1 2 := by decide +kernel

theorem pk127_single3 : ∃ J∈(markedPool 350 1600 127 1).powerset,
    3∈J ∧ 127∣(∑ j∈J,(markedPool 350 1600 127 1).lcm id/j) := by
  refine ⟨{3,4,5,7,11},by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem pk127_single9 : ∃ J∈(markedPool 350 1600 127 1).powerset,
    9∈J ∧ 127∣(∑ j∈J,(markedPool 350 1600 127 1).lcm id/j) := by
  refine ⟨{4,7,9},by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem packet_hyperedge (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    127∣(gridMass S).den ∨ 191∣(gridMass S).den ∨ 571∣(gridMass S).den := by
  by_contra! h
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have hn1:382∉S:=by
    intro hh
    exact h.2.1 (by simpa using marked_select S 350 1600 191 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hs pk191 (by simpa using hh))
  have hn2:1142∉S:=by
    intro hh
    exact h.2.2 (by simpa using marked_select S 350 1600 571 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) hs pk571 (by simpa using hh))
  have h1:381∈S:=(hg.2.2 381 (by decide) (by decide)).resolve_right hn1
  have h2:1143∈S:=(hg.2.2 1142 (by decide) (by decide)).resolve_left hn2
  apply h.1
  have hp:=packet_select S 350 1600 127 1 {3,9}
    (by decide) (by decide) (by decide) hs pk127
  apply (show 127^1∣(gridMass S).den → 127∣(gridMass S).den from by simp)
  apply hp
  intro k hk
  simp at hk
  rcases hk with rfl|rfl
  · simpa using h1
  · simpa using h2
#print axioms pk127_single3
#print axioms pk127_single9
#print axioms packet_hyperedge
theorem pkIndependent : Disjoint pcOld {127,191,571} := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hp
  have hh:∀ i∈cvI,Disjoint (cvV i) ({127,191,571}:Finset ℕ):=by
    intro j hj
    have hj':j<35:=Finset.mem_range.mp hj
    interval_cases j <;> decide +kernel
  exact Finset.disjoint_left.mp (hh i hi) h hq
#print axioms pkIndependent
def pkV:Finset ℕ:={127,191,571}
theorem pkNewDisjoint : Disjoint pcNew pkV := by decide +kernel
theorem pkExactDisjoint : Disjoint ecV pkV := by decide +kernel
theorem pkMarkedDisjoint : Disjoint mkV pkV := by decide +kernel
theorem pkBound (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600):
    127≤∏ p∈pkV.filter (fun p=>p∣(gridMass S).den),p := by
  let D:=(gridMass S).den
  have h:∀ C∈pkV.powerset,(127∈C∨191∈C∨571∈C)→127≤∏ p∈C,p:=by decide +kernel
  apply h _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  simpa [pkV,D] using packet_hyperedge S hS hg
theorem pkCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈cvI,cvB i)*330625*(181*197*227*193)*(157*137*149)*127≤(gridMass S).den := by
  classical
  let D:=(gridMass S).den
  let A:=pcOld.filter (fun p=>p∣D)
  let B:=pcNew.filter (fun p=>p^(pcExp p)∣D)
  let C:=ecV.filter (fun p=>p∣D)
  let F:=mkV.filter (fun p=>p∣D)
  let G:=pkV.filter (fun p=>p∣D)
  have hG:G⊆pkV:=Finset.filter_subset _ _
  have hF:F⊆mkV:=Finset.filter_subset _ _
  have hA:A⊆pcOld:=Finset.filter_subset _ _
  have hB:B⊆pcNew:=Finset.filter_subset _ _
  have hC:C⊆ecV:=Finset.filter_subset _ _
  have hAB:Disjoint A B:=Disjoint.mono hA hB pcDisjoint
  have hAC:Disjoint A C:=Disjoint.mono hA hC ecDisjoint
  have hBC:Disjoint B C:=Disjoint.mono hB hC ecNewDisjoint
  have hABC:Disjoint (A∪B) C:=Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩
  have hAF:Disjoint A F:=Disjoint.mono hA hF mkOldDisjoint
  have hBF:Disjoint B F:=Disjoint.mono hB hF mkNewDisjoint
  have hCF:Disjoint C F:=Disjoint.mono hC hF mkExactDisjoint
  have hABCF:Disjoint (A∪B∪C) F:=Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAF,hBF⟩,hCF⟩
  have hAG:Disjoint A G:=Disjoint.mono hA hG (show Disjoint pcOld pkV from pkIndependent)
  have hBG:Disjoint B G:=Disjoint.mono hB hG pkNewDisjoint
  have hCG:Disjoint C G:=Disjoint.mono hC hG pkExactDisjoint
  have hFG:Disjoint F G:=Disjoint.mono hF hG pkMarkedDisjoint
  have hABCFG:Disjoint (A∪B∪C∪F) G:=Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAG,hBG⟩,hCG⟩,hFG⟩
  have hg':∀ p∈G,pcExp p=1:=by
    intro p hp
    have hn:¬p∈pcNew:=fun h=>Finset.disjoint_left.mp pkNewDisjoint h (hG hp)
    simp [pcNew] at hn
    simp [pcExp,hn.1,hn.2.1]
  have hf:∀ p∈F,pcExp p=1:=by
    intro p hp
    have hn:¬p∈pcNew:=fun h=>Finset.disjoint_left.mp mkNewDisjoint h (hF hp)
    simp [pcNew] at hn
    simp [pcExp,hn.1,hn.2.1]
  have hx:∀ p∈A,pcExp p=1:=by
    intro p hp
    have hn:¬p∈pcNew:=fun h=>Finset.disjoint_left.mp pcDisjoint (hA hp) h
    simp [pcNew] at hn
    simp [pcExp,hn.1,hn.2.1]
  have hy:∀ p∈C,pcExp p=1:=by
    intro p hp
    have hn:¬p∈pcNew:=fun h=>Finset.disjoint_left.mp ecNewDisjoint h (hC hp)
    simp [pcNew] at hn
    simp [pcExp,hn.1,hn.2.1]
  have hp:∀ p∈A∪B∪C,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with he|he
    · rcases Finset.mem_union.mp he with he|he
      · exact pcOldPrime p (hA he)
      · have h:∀ p∈pcNew,p.Prime:=by decide +kernel
        exact h p (hB he)
    · have h:∀ p∈ecV,p.Prime:=by decide +kernel
      exact h p (hC he)
  have hd:∀ p∈A∪B∪C,p^(pcExp p)∣D:=by
    intro p hp
    rcases Finset.mem_union.mp hp with he|he
    · rcases Finset.mem_union.mp he with he|he
      · rw [hx p he,pow_one]
        exact (Finset.mem_filter.mp he).2
      · exact (Finset.mem_filter.mp he).2
    · rw [hy p he,pow_one]
      exact (Finset.mem_filter.mp he).2
  have hp':∀ p∈A∪B∪C∪F,p.Prime:=by
    intro p h
    rcases Finset.mem_union.mp h with h|h
    · exact hp p h
    · exact (show ∀ p∈mkV,p.Prime from by decide +kernel) p (hF h)
  have hd':∀ p∈A∪B∪C∪F,p^(pcExp p)∣D:=by
    intro p h
    rcases Finset.mem_union.mp h with h|h
    · exact hd p h
    · rw [hf p h,pow_one]
      exact (Finset.mem_filter.mp h).2
  have hp'':∀ p∈A∪B∪C∪F∪G,p.Prime:=by
    intro p h
    rcases Finset.mem_union.mp h with h|h
    · exact hp' p h
    · exact (show ∀ p∈pkV,p.Prime from by decide +kernel) p (hG h)
  have hd'':∀ p∈A∪B∪C∪F∪G,p^(pcExp p)∣D:=by
    intro p h
    rcases Finset.mem_union.mp h with h|h
    · exact hd' p h
    · rw [hg' p h,pow_one]
      exact (Finset.mem_filter.mp h).2
  have hprod:=power_product_dvd (A∪B∪C∪F∪G) pcExp D hp'' hd''
  rw [Finset.prod_union hABCFG] at hprod
  have h₄:(∏ p∈G,p^(pcExp p))=∏ p∈G,p:=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hg' p hp,pow_one]
  rw [h₄] at hprod
  rw [Finset.prod_union hABCF] at hprod
  have h₃:(∏ p∈F,p^(pcExp p))=∏ p∈F,p:=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hf p hp,pow_one]
  rw [h₃] at hprod
  rw [Finset.prod_union hABC,Finset.prod_union hAB] at hprod
  have h₁:(∏ p∈A,p^(pcExp p))=∏ p∈A,p:=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hx p hp,pow_one]
  have h₂:(∏ p∈C,p^(pcExp p))=∏ p∈C,p:=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hy p hp,pow_one]
  rw [h₁,h₂] at hprod
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pcOldBound S hS hg) (pcNewBound D (pcContacts S hS hg))) (ecBound D (ecRequired S hS hg))) (mkBound S hS hg)) (pkBound S hS hg)).trans
    (Nat.le_of_dvd (gridMass S).den_pos hprod)
#print axioms pkCombined
end Erdos287.CompactPole
