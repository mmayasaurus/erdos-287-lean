import CompactDemandGridPositiveWrap
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def filteredGridDivisors (p K E t u:ℕ):Finset ℕ :=
  (t*p*u-E^2).divisors.filter (fun d=>
    t∣d+E ∧ E < (d+E)/t ∧ (d+E)/t≤K ∧
    E≤(t*p*u-E^2)/d ∧ t∣(t*p*u-E^2)/d-E ∧
    E < ((t*p*u-E^2)/d-E)/t ∧ ((t*p*u-E^2)/d-E)/t≤K)

theorem inverse_grid_filtered_factor (p K E i j t:ℕ) [Fact p.Prime]
    (hE:0 < E) (hi:E < i) (hj:E < j) (hib:i≤K) (hjb:j≤K)
    (hp:K < p) (ht:0 < t) (htb:t≤4*E)
    (h:(i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    ∃ u:ℕ,0 < u ∧ u≤5*E*K^2/p ∧
       t*i-E∈filteredGridDivisors p K E t u := by
  obtain ⟨u,hu,hub,hcross,hfac,hN⟩:=inverse_grid_positive_wrap p K E i j t hE hi hj hib hjb hp ht htb h
  have hti:E < t*i:=by have :=Nat.le_mul_of_pos_left i ht;omega
  have hpos:0 < t*i-E:=by omega
  have hdiv:(t*p*u-E^2)/(t*i-E)=t*j+E:=by
    rw [←hfac,Nat.mul_comm,Nat.mul_div_cancel _ hpos]
  have hsum:t*i-E+E=t*i:=by omega
  have h1:(t*i-E+E)/t=i:=by rw [hsum,Nat.mul_comm,Nat.mul_div_cancel _ ht]
  refine ⟨u,hu,hub,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨t*j+E,hfac.symm⟩,by omega⟩,?_⟩⟩
  rw [hsum,hdiv, Nat.add_sub_cancel, Nat.mul_comm t i, Nat.mul_div_cancel _ ht]
  have h2:(t*j)/t=j:=by rw [Nat.mul_comm,Nat.mul_div_cancel _ ht]
  rw [h2]
  exact ⟨dvd_mul_left _ _,hi,hib,by omega,dvd_mul_right _ _,hj,hjb⟩

theorem inverse_grid_filtered_budget (p K E t:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hE:0 < E) (hp:K < p) (ht:0 < t) (htb:t≤4*E)
    (h:∀ i∈A,∃ j:ℕ,E < i ∧ i≤K ∧ E < j ∧ j≤K ∧
      (i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    A.card≤∑ u∈Finset.Icc 1 (5*E*K^2/p),(filteredGridDivisors p K E t u).card := by
  classical
  let f:ℕ→ℕ:=fun i=>t*i-E
  let U:=Finset.Icc 1 (5*E*K^2/p)
  have hinj:Set.InjOn f A:=by
    intro i hi j hj he
    obtain ⟨x,hi0,_,_,_,_⟩:=h i hi
    obtain ⟨y,hj0,_,_,_,_⟩:=h j hj
    have hi':E≤t*i:=hi0.le.trans (Nat.le_mul_of_pos_left i ht)
    have hj':E≤t*j:=hj0.le.trans (Nat.le_mul_of_pos_left j ht)
    change t*i-E=t*j-E at he
    exact Nat.eq_of_mul_eq_mul_left ht (by omega)
  have hsub:A.image f⊆U.biUnion (filteredGridDivisors p K E t):=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨j,hi',hib,hj',hjb,he⟩:=h i hi
    obtain ⟨u,hu,hub,hmem⟩:=inverse_grid_filtered_factor p K E i j t hE hi' hj' hib hjb hp ht htb he
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_Icc.mpr ⟨hu,hub⟩,hmem⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

#print axioms inverse_grid_filtered_factor
#print axioms inverse_grid_filtered_budget
end Erdos287
