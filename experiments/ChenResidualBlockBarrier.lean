import ChenResidualBlockCheck
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The block check needs to remove a genuine denominator factor.
If deleting a whole block does not change the LCM, every subset
passes the exact residual-grid test. -/
theorem residual_block_grid_barrier (V D T A:Finset ℕ) (z:ℚ)
    (hV:∀ n∈V,0<n) (hT:T⊆V\D) (hA:A⊆T)
    (hz:residualGridAllowed V D z)
    (hL:(V\D).lcm id=((V\D)\T).lcm id):
    residualGridAllowed (V\(T\A)) (D∪A) z := by
  let R:=V\D
  let L:=(R\T).lcm id
  have hR:(V\(T\A))\(D∪A)=R\T:=by
    ext n
    simp only [R,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨⟨hV,hnt⟩,hnd⟩
      exact ⟨⟨hV,fun hd=>hnd (Or.inl hd)⟩,fun ht=>hnt ⟨ht,fun ha=>hnd (Or.inr ha)⟩⟩
    · rintro ⟨⟨hv,hd⟩,ht⟩
      exact ⟨⟨hv,fun h=>ht h.1⟩,fun h=>h.elim hd (fun ha=>ht (hA ha))⟩
  have hAD:Disjoint D A:=by
    apply Finset.disjoint_left.mpr
    exact fun n hd ha=>(Finset.mem_sdiff.mp (hT (hA ha))).2 hd
  have hzd:(z-∑ n∈D,(1:ℚ)/n).den∣L:=by
    unfold residualGridAllowed at hz
    rwa [hL] at hz
  have hAd:(∑ n∈A,(1:ℚ)/n).den∣L:=by
    apply CompactPole.sum_den_dvd_common
    intro n hn
    rw [one_div,Rat.inv_natCast_den_of_pos (hV n (Finset.mem_sdiff.mp (hT (hA hn))).1)]
    change n∣(R\T).lcm id
    rw [←hL]
    exact Finset.dvd_lcm (hT (hA hn))
  unfold residualGridAllowed
  rw [hR,Finset.sum_union hAD,show z-((∑ n∈D,(1:ℚ)/n)+(∑ n∈A,(1:ℚ)/n))=(z-∑ n∈D,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n) by ring]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hzd hAd)

#print axioms residual_block_grid_barrier
end
end Erdos287
