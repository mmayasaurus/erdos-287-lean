import CompactMarkedPole
import CompactExactContactFixture
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem marked7 : markedOK 350 1600 7 3 2 := by decide +kernel
theorem marked229 : markedOK 350 1600 229 1 3 := by decide +kernel
theorem marked19 : markedOK 350 1600 19 2 2 := by decide +kernel
theorem marked241 : markedOK 350 1600 241 1 3 := by decide +kernel

theorem marked7_row_cancels : ∃ J∈(markedPool 350 1600 7 3).powerset,
    J.Nonempty ∧ 7∣(∑ j∈J,(markedPool 350 1600 7 3).lcm id/j) := by
  refine ⟨{3,4},by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem marked19_row_cancels : ∃ J∈(markedPool 350 1600 19 2).powerset,
    J.Nonempty ∧ 19∣(∑ j∈J,(markedPool 350 1600 19 2).lcm id/j) := by
  refine ⟨{1,3,4},by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem marked_fixture (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (343∣(gridMass S).den∨229∣(gridMass S).den) ∧
    (361∣(gridMass S).den∨241∣(gridMass S).den) := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h1:=marked_contact S 350 1600 7 229 3 1 2 3 686
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked7 marked229
  have h2:=marked_contact S 350 1600 19 241 2 1 2 3 722
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked19 marked241
  simpa using And.intro h1 h2

#print axioms marked7_row_cancels
#print axioms marked19_row_cancels
#print axioms marked_fixture

theorem marked_941_left : markedOK 350 1600 941 1 1 := by decide +kernel
theorem marked_941_right : markedOK 350 1600 157 1 6 := by decide +kernel
theorem contact_941 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    941∣(gridMass S).den∨157∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 941 157 1 1 1 6 941
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_941_left marked_941_right
  simpa using h
#print axioms contact_941

theorem marked_1042_left : markedOK 350 1600 521 1 2 := by decide +kernel
theorem marked_1042_right : markedOK 350 1600 149 1 7 := by decide +kernel
theorem contact_1042 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    521∣(gridMass S).den∨149∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 521 149 1 1 2 7 1042
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1042_left marked_1042_right
  simpa using h
#print axioms contact_1042

theorem marked_1096_left : markedOK 350 1600 137 1 8 := by decide +kernel
theorem marked_1096_right : markedOK 350 1600 1097 1 1 := by decide +kernel
theorem contact_1096 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    137∣(gridMass S).den∨1097∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 137 1097 1 1 8 1 1096
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1096_left marked_1096_right
  simpa using h
#print axioms contact_1096

theorem marked_1191_left : markedOK 350 1600 397 1 3 := by decide +kernel
theorem marked_1191_right : markedOK 350 1600 149 1 8 := by decide +kernel
theorem contact_1191 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    397∣(gridMass S).den∨149∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 397 149 1 1 3 8 1191
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1191_left marked_1191_right
  simpa using h
#print axioms contact_1191

theorem marked_1192_left : markedOK 350 1600 149 1 8 := by decide +kernel
theorem marked_1192_right : markedOK 350 1600 1193 1 1 := by decide +kernel
theorem contact_1192 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    149∣(gridMass S).den∨1193∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 149 1193 1 1 8 1 1192
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1192_left marked_1192_right
  simpa using h
#print axioms contact_1192

theorem marked_1569_left : markedOK 350 1600 523 1 3 := by decide +kernel
theorem marked_1569_right : markedOK 350 1600 157 1 10 := by decide +kernel
theorem contact_1569 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    523∣(gridMass S).den∨157∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 523 157 1 1 3 10 1569
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1569_left marked_1569_right
  simpa using h
#print axioms contact_1569

theorem marked_1570_left : markedOK 350 1600 157 1 10 := by decide +kernel
theorem marked_1570_right : markedOK 350 1600 1571 1 1 := by decide +kernel
theorem contact_1570 (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    157∣(gridMass S).den∨1571∣(gridMass S).den := by
  have hs:∀ n∈S,350≤n∧n≤1600:=fun n hn=>Finset.mem_Icc.mp (hS hn)
  have h:=marked_contact S 350 1600 157 1571 1 1 10 1 1570
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hg.2.2 (by decide) (by decide) (by decide) (by decide) marked_1570_left marked_1570_right
  simpa using h
#print axioms contact_1570

def mkV : Finset ℕ := {941,157,137,1097,149,1193}
theorem mkAvoid : ∀ i∈cvI,Disjoint (cvV i) mkV := by
  intro i hi
  have h:i<35:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel

theorem mkOldDisjoint : Disjoint pcOld mkV := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hp
  exact Finset.disjoint_left.mp (mkAvoid i hi) h hq
theorem mkNewDisjoint : Disjoint pcNew mkV := by decide +kernel
theorem mkExactDisjoint : Disjoint ecV mkV := by decide +kernel
theorem mkBound (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    157*137*149≤∏ p∈mkV.filter (fun p=>p∣(gridMass S).den),p := by
  let D:=(gridMass S).den
  let E:List (ℕ×ℕ):=[(941,157),(137,1097),(149,1193)]
  have h1:=contact_941 S hS hg
  have h2:=contact_1096 S hS hg
  have h3:=contact_1192 S hS hg
  apply contact_cover_bound E mkV D (157*137*149)
  · intro e he
    simp [E] at he
    rcases he with h|h|h <;> subst e <;> assumption
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem mkCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈cvI,cvB i)*330625*(181*197*227*193)*(157*137*149)≤(gridMass S).den := by
  classical
  let D:=(gridMass S).den
  let A:=pcOld.filter (fun p=>p∣D)
  let B:=pcNew.filter (fun p=>p^(pcExp p)∣D)
  let C:=ecV.filter (fun p=>p∣D)
  let F:=mkV.filter (fun p=>p∣D)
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
  have hprod:=power_product_dvd (A∪B∪C∪F) pcExp D hp' hd'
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
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pcOldBound S hS hg) (pcNewBound D (pcContacts S hS hg))) (ecBound D (ecRequired S hS hg))) (mkBound S hS hg)).trans
    (Nat.le_of_dvd (gridMass S).den_pos hprod)
#print axioms mkCombined
end Erdos287.CompactPole
