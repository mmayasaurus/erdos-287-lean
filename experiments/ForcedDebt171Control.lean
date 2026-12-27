import ForcedDebt171Transfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def forced171AllOmissions : Finset ℕ := {41,53,37,74,79,89,97,111,124}
def forced171StrongGapWitness : Finset ℕ := {26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,57,59,61,63,65,67,68,70,72,73,75,77,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,123,125,127,129,131,133,135,137,139,141,143,145,147,149,151,153,155,157,159,161,163,165,167,169,171}

theorem forced171_strong_gap_control :
    forcedDebt171Required⊆forced171StrongGapWitness ∧
    forced171StrongGapWitness⊆Finset.Icc 26 171 ∧
    Disjoint forced171StrongGapWitness forced171AllOmissions ∧
    gapSafe forced171StrongGapWitness 26 171 ∧
    gridMass forced171StrongGapWitness<1 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  refine ⟨by decide,by decide,?_⟩
  intro i hi hj
  exact (show ∀ i∈Finset.Ico 26 171,i∈forced171StrongGapWitness∨i+1∈forced171StrongGapWitness from by decide +kernel) i (Finset.mem_Ico.mpr ⟨hi,hj⟩)

theorem forced171_mass_floor (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hR:forcedDebt171Required⊆S) (hg:gapSafe S 26 171)
    (hM:∀ p∈debt171Rows,debt171ActualRow S p∈debt171Menu p) :
    (1024:ℚ)/1000 < gridMass S := by
  classical
  let R:=fun p:ℕ=>S.filter (fun n=>p∣n)
  let U:=debt171Rows.biUnion R
  have hd:(debt171Rows : Set ℕ).PairwiseDisjoint R:=by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro n hn1 hn2
    have h1:=Finset.mem_filter.mp hn1
    have h2:=Finset.mem_filter.mp hn2
    exact hne (debt171_unique_owner n p q (hS h1.1) hp hq h1.2 h2.2)
  have hU:U⊆S:=by
    intro n hn
    obtain ⟨p,hp,hpn⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hpn).1
  have he:S\U=debt171Core S:=by
    ext n
    simp only [U,debt171Core,Finset.mem_sdiff,Finset.mem_biUnion,R,Finset.mem_filter]
    constructor
    · rintro ⟨hn,hnot⟩
      exact ⟨hn,fun p hp hd=>hnot ⟨p,hp,hn,hd⟩⟩
    · rintro ⟨hn,hall⟩
      refine ⟨hn,?_⟩
      rintro ⟨p,hp,_,hd⟩
      exact hall p hp hd
  have hl:∀ p∈debt171Rows,forcedDebt171RowMin p≤∑ n∈R p,forcedDebt171Cost n:=by
    intro p hp
    have hp0:0<p:=by
      have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
      omega
    have hh:=forcedDebt171_local p hp (debt171ActualRow S p) (hM p hp) (by
      intro hp
      subst p
      apply Finset.mem_filter.mpr
      exact ⟨by decide,hg.2.1⟩)
    change _≤∑ n∈S.filter (fun n=>p∣n),_
    rw [←debt171_row_image S p hp hS,Finset.sum_image (fun _ _ _ _ hab=>Nat.eq_of_mul_eq_mul_left hp0 hab)]
    exact hh
  have hrows:=Finset.sum_le_sum hl
  rw [←Finset.sum_biUnion hd] at hrows
  have hcore:=forcedDebt171_core_bound S hS hR
  have hsplit:=Finset.sum_sdiff (f:=forcedDebt171Cost) hU
  rw [he] at hsplit
  have hgap:=weighted_gap_site_charge S forcedDebt171Edges 26 171 hg (by exact subset_rfl) forcedDebt171Weight forcedDebt171_weights_nonneg
  have hsite:(∑ n∈S,weightedSiteCharge forcedDebt171Edges forcedDebt171Weight n)=∑ n∈S,forcedDebt171Site n:=
    Finset.sum_congr rfl (fun n hn=>forcedDebt171_site_eq n (hS hn))
  rw [hsite] at hgap
  have hcost:(∑ n∈S,forcedDebt171Cost n)=1000000*gridMass S-∑ n∈S,forcedDebt171Site n:=by
    unfold forcedDebt171Cost
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [←Finset.mul_sum]
    simp [gridMass,one_div]
  have htotal : (1024000:ℚ) < (∑ p∈debt171Rows,forcedDebt171RowMin p)+
      (∑ n∈forcedDebt171Core,forcedDebt171CoreMin n)+
      (∑ i∈forcedDebt171Edges,forcedDebt171Weight i):=by decide +kernel
  linarith
#print axioms forced171_strong_gap_control
#print axioms forced171_mass_floor
end Erdos287
