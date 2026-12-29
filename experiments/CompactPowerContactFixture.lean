import CompactPowerCover
import CompactCoverFixture
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pcOld : Finset ℕ := cvI.biUnion cvV
def pcNew : Finset ℕ := {5,23,313,353,397,1249}
def pcExp (p:ℕ) : ℕ := if p=5 then 4 else if p=23 then 2 else 1
theorem pcOldPrime : ∀ p∈pcOld,p.Prime := by
  intro p hp
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hp
  exact cvPrime i hi p h
theorem pcOldAvoid : ∀ i∈cvI,Disjoint (cvV i) pcNew := by
  intro i hi
  have hh:i<35:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel
theorem pcDisjoint : Disjoint pcOld pcNew := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hp
  exact Finset.disjoint_left.mp (pcOldAvoid i hi) h hq
theorem pcOldBound (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈cvI,cvB i)≤∏ p∈pcOld.filter (fun p=>p∣(gridMass S).den),p := by
  classical
  let D:=(gridMass S).den
  let W:=fun i=>(cvV i).filter (fun p=>p∣D)
  have hh:pcOld.filter (fun p=>p∣D)=cvI.biUnion W:=by
    ext p
    simp only [pcOld,Finset.mem_filter,Finset.mem_biUnion,W]
    aesop
  rw [hh]
  have hW:(↑cvI:Set ℕ).PairwiseDisjoint W:=by
    intro i hi j hj hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (cvDisjoint hi hj hij)
  rw [Finset.prod_biUnion hW]
  apply Finset.prod_le_prod
  intro i hi
  let C:=(cvV i).filter (fun p=>p∣D)
  have hC:C∈(cvV i).powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcheck:=cvBound i (Finset.mem_range.mp hi) C hC
  have hh:(∀ e∈cvPairs i,e.1∈C ∨ e.2∈C) → cvB i≤∏ p∈C,p:=of_decide_eq_true hcheck
  apply hh
  intro e he
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
  obtain ⟨_,_,hp,hq,_,_,_,_,_,_⟩:=cvRows i hi f hf
  rcases cvRequired S hS hg i hi (f.1,f.2.1) (List.mem_map.mpr ⟨f,hf,rfl⟩) with hd|hd
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hd⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hq,hd⟩)
theorem pcContacts (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (5^4∣(gridMass S).den∨313∣(gridMass S).den) ∧
    (1249∣(gridMass S).den∨5^4∣(gridMass S).den) ∧
    (23^2∣(gridMass S).den∨353∣(gridMass S).den) ∧
    (23^2∣(gridMass S).den∨397∣(gridMass S).den) := by
  have hs:∀ d∈S,0<d∧d≤1600:=by
    intro d hd
    have hh:=Finset.mem_Icc.mp (hS hd)
    omega
  have h1:=power_contact_factor S 350 1600 5 313 4 1 625 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs hg.2.2 (by decide) (by decide) (by decide) (by decide)
  have h2:=power_contact_factor S 350 1600 1249 5 1 4 1249 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs hg.2.2 (by decide) (by decide) (by decide) (by decide)
  have h3:=power_contact_factor S 350 1600 23 353 2 1 1058 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs hg.2.2 (by decide) (by decide) (by decide) (by decide)
  have h4:=power_contact_factor S 350 1600 23 397 2 1 1587 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hs hg.2.2 (by decide) (by decide) (by decide) (by decide)
  simpa only [pow_one] using And.intro h1 (And.intro h2 (And.intro h3 h4))

def pcOkay (C:Finset ℕ) : Bool := decide
  (((5∈C∨313∈C) ∧ (1249∈C∨5∈C) ∧ (23∈C∨353∈C) ∧ (23∈C∨397∈C)) →
  330625≤∏ p∈C,p^(pcExp p))
theorem pcNewBound (D:ℕ)
    (h:(5^4∣D∨313∣D) ∧ (1249∣D∨5^4∣D) ∧ (23^2∣D∨353∣D) ∧ (23^2∣D∨397∣D)) :
    330625≤∏ p∈pcNew.filter (fun p=>p^(pcExp p)∣D),p^(pcExp p) := by
  let C:=pcNew.filter (fun p=>p^(pcExp p)∣D)
  have hc:C∈pcNew.powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have ht:∀ C∈pcNew.powerset,pcOkay C=true:=by decide +kernel
  have hh:((5∈C∨313∈C) ∧ (1249∈C∨5∈C) ∧ (23∈C∨353∈C) ∧ (23∈C∨397∈C)) →
      330625≤∏ p∈C,p^(pcExp p):=of_decide_eq_true (ht C hc)
  apply hh
  simpa [C,pcNew,pcExp] using h

theorem pcCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈cvI,cvB i)*330625≤(gridMass S).den := by
  classical
  let D:=(gridMass S).den
  let A:=pcOld.filter (fun p=>p∣D)
  let B:=pcNew.filter (fun p=>p^(pcExp p)∣D)
  have hA:A⊆pcOld:=Finset.filter_subset _ _
  have hB:B⊆pcNew:=Finset.filter_subset _ _
  have hh:Disjoint A B:=Disjoint.mono hA hB pcDisjoint
  have hx:∀ p∈A,pcExp p=1:=by
    intro p hp
    have hn:¬p∈pcNew:=fun h=>Finset.disjoint_left.mp pcDisjoint (hA hp) h
    simp [pcNew] at hn
    simp [pcExp,hn.1,hn.2.1]
  have hp:∀ p∈A∪B,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with he|he
    · exact pcOldPrime p (hA he)
    · have h:∀ p∈pcNew,p.Prime:=by decide +kernel
      exact h p (hB he)
  have hd:∀ p∈A∪B,p^(pcExp p)∣D:=by
    intro p hp
    rcases Finset.mem_union.mp hp with he|he
    · rw [hx p he,pow_one]
      exact (Finset.mem_filter.mp he).2
    · exact (Finset.mem_filter.mp he).2
  have hprod:=power_product_dvd (A∪B) pcExp D hp hd
  rw [Finset.prod_union hh] at hprod
  have hc:(∏ p∈A,p^(pcExp p))=∏ p∈A,p:=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hx p hp,pow_one]
  rw [hc] at hprod
  exact (Nat.mul_le_mul (pcOldBound S hS hg) (pcNewBound D (pcContacts S hS hg))).trans
    (Nat.le_of_dvd (gridMass S).den_pos hprod)
#print axioms pcCombined
end Erdos287.CompactPole
