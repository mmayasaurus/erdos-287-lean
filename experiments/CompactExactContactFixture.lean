import CompactExactPowerPole
import CompactPowerContactFixture
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ecV : Finset ℕ := {181,197,227,193,317,1087,787,1181,907,1361,773}
def ecEdges : List (ℕ×ℕ) := [(181,1087),(181,317),(787,197),(1181,197),(907,227),(1361,227),(193,773)]
def ecX : List ℕ := [1086,1267,787,1181,907,1361,772]
theorem ec181 : ∀ J⊆poleCofactors 8,J.Nonempty→¬181∣(∑ j∈J,poleGrid 8/j) :=
  exact_pool_of_powerset 8 181 (by decide +kernel)
theorem ec197 : ∀ J⊆poleCofactors 8,J.Nonempty→¬197∣(∑ j∈J,poleGrid 8/j) :=
  exact_pool_of_powerset 8 197 (by decide +kernel)
theorem ec227 : ∀ J⊆poleCofactors 7,J.Nonempty→¬227∣(∑ j∈J,poleGrid 7/j) :=
  exact_pool_of_powerset 7 227 (by decide +kernel)
theorem ec193 : ∀ J⊆poleCofactors 8,J.Nonempty→¬193∣(∑ j∈J,poleGrid 8/j) :=
  exact_pool_of_powerset 8 193 (by decide +kernel)

theorem ecRequired (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    ∀ e∈ecEdges,e.1∣(gridMass S).den∨e.2∣(gridMass S).den := by
  have hs:∀ d∈S,0<d∧d≤1600:=by
    intro d hd
    have hh:=Finset.mem_Icc.mp (hS hd)
    omega
  have h1:=exact_power_contact_factor S 350 1600 181 1087 1 1 1086 (by decide) (by decide)
    (by decide) (by decide) ec181 (small_budget_exact _ _ (by decide+kernel)) hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h2:=exact_power_contact_factor S 350 1600 181 317 1 1 1267 (by decide) (by decide)
    (by decide) (by decide) ec181 (small_budget_exact _ _ (by decide+kernel)) hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h3:=exact_power_contact_factor S 350 1600 787 197 1 1 787 (by decide) (by decide)
    (by decide) (by decide) (small_budget_exact _ _ (by decide+kernel)) ec197 hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h4:=exact_power_contact_factor S 350 1600 1181 197 1 1 1181 (by decide) (by decide)
    (by decide) (by decide) (small_budget_exact _ _ (by decide+kernel)) ec197 hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h5:=exact_power_contact_factor S 350 1600 907 227 1 1 907 (by decide) (by decide)
    (by decide) (by decide) (small_budget_exact _ _ (by decide+kernel)) ec227 hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h6:=exact_power_contact_factor S 350 1600 1361 227 1 1 1361 (by decide) (by decide)
    (by decide) (by decide) (small_budget_exact _ _ (by decide+kernel)) ec227 hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  have h7:=exact_power_contact_factor S 350 1600 193 773 1 1 772 (by decide) (by decide)
    (by decide) (by decide) ec193 (small_budget_exact _ _ (by decide+kernel)) hs hg.2.2
    (by decide) (by decide) (by decide) (by decide)
  intro e he
  simp [ecEdges] at he
  rcases he with h|h|h|h|h|h|h <;> subst e <;> simp only [pow_one] at h1 h2 h3 h4 h5 h6 h7 <;> assumption

theorem ecAvoid : ∀ i∈cvI,Disjoint (cvV i) ecV := by
  intro i hi
  have h:i<35:=Finset.mem_range.mp hi
  interval_cases i <;> decide +kernel

theorem ecDisjoint : Disjoint pcOld ecV := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hp
  exact Finset.disjoint_left.mp (ecAvoid i hi) h hq

theorem ecNewDisjoint : Disjoint pcNew ecV := by decide +kernel

-- Each independent edge contributes its smaller prime. These four edges
-- use eight distinct primes, so the lower bound is already sharp.
theorem ecBound (D:ℕ)
    (hr:∀ e∈ecEdges,e.1∣D∨e.2∣D) :
    181*197*227*193≤∏ p∈ecV.filter (fun p=>p∣D),p := by
  let I:=Finset.range 4
  let p:ℕ→ℕ:=fun i=>([181,197,227,193]:List ℕ)[i]?.getD 0
  let q:ℕ→ℕ:=fun i=>([1087,787,907,773]:List ℕ)[i]?.getD 0
  have hreq:∀ i∈I,p i∣D∨q i∣D:=by
    intro i hi
    have hh:i<4:=Finset.mem_range.mp hi
    interval_cases i
    · exact hr (181,1087) (by decide)
    · exact (hr (787,197) (by decide)).symm
    · exact (hr (907,227) (by decide)).symm
    · exact hr (193,773) (by decide)
  obtain ⟨r,hr',hd⟩:=disjoint_prime_disjunction_product I p q D (by decide) (by decide) hreq
  have hrd:∀ i∈I,r i∣D:=by
    intro i hi
    apply dvd_trans _ hd
    exact Finset.dvd_prod_of_mem r hi
  have hv:∀ i∈I,r i∈ecV:=by
    intro i hi
    rcases hr' i hi with h|h
    · rw [h]; exact (show ∀ j∈I,p j∈ecV from by decide) i hi
    · rw [h]; exact (show ∀ j∈I,q j∈ecV from by decide) i hi
  have hsep:∀ i∈I,∀ j∈I,i≠j→p i≠p j∧p i≠q j∧q i≠p j∧q i≠q j:=by decide
  have hinj:Set.InjOn r ↑I:=by
    intro i hi j hj he
    by_contra hij
    obtain ⟨h1,h2,h3,h4⟩:=hsep i hi j hj hij
    rcases hr' i hi with h|h <;> rcases hr' j hj with h'|h' <;> rw [h,h'] at he <;> contradiction
  have hsub:I.image r⊆ecV.filter (fun p=>p∣D):=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨hv i hi,hrd i hi⟩
  calc
    181*197*227*193 = ∏ i∈I,min (p i) (q i):=by decide +kernel
    _ ≤ ∏ i∈I,r i:=by
      apply Finset.prod_le_prod
      intro i hi
      rcases hr' i hi with h|h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    _ = ∏ x∈I.image r,x:=by rw [Finset.prod_image hinj]
    _ ≤ _:=Finset.prod_le_prod_of_subset_of_one_le hsub (fun x hx _=>by
      have h:∀ p∈ecV,p.Prime:=by decide +kernel
      exact (h x (Finset.mem_filter.mp hx).1).one_lt.le)

theorem ecCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600)
    (hg:compactGapSafe S 350 1600) :
    (∏ i∈cvI,cvB i)*330625*(181*197*227*193)≤(gridMass S).den := by
  classical
  let D:=(gridMass S).den
  let A:=pcOld.filter (fun p=>p∣D)
  let B:=pcNew.filter (fun p=>p^(pcExp p)∣D)
  let C:=ecV.filter (fun p=>p∣D)
  have hA:A⊆pcOld:=Finset.filter_subset _ _
  have hB:B⊆pcNew:=Finset.filter_subset _ _
  have hC:C⊆ecV:=Finset.filter_subset _ _
  have hAB:Disjoint A B:=Disjoint.mono hA hB pcDisjoint
  have hAC:Disjoint A C:=Disjoint.mono hA hC ecDisjoint
  have hBC:Disjoint B C:=Disjoint.mono hB hC ecNewDisjoint
  have hABC:Disjoint (A∪B) C:=Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩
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
  have hprod:=power_product_dvd (A∪B∪C) pcExp D hp hd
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
  exact (Nat.mul_le_mul (Nat.mul_le_mul (pcOldBound S hS hg) (pcNewBound D (pcContacts S hS hg))) (ecBound D (ecRequired S hS hg))).trans
    (Nat.le_of_dvd (gridMass S).den_pos hprod)
#print axioms ecCombined
end Erdos287.CompactPole
