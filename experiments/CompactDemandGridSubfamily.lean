import CompactDemandGridSeparatedTransfer
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem inverse_grid_separated_subdemand_rank (p K E:ℕ) [Fact p.Prime]
    (R D B F:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (hE:0 < E) (hK:E≤K) (hBD:B⊆D) (hD:∀ d∈B,0 < d ∧ d≤K) (hp:K < p) (hpM:4*E < p)
    (hsep:∀ i∈B,∀ j∈B,i≠j→∀ t:ℕ,0 < t→t≤4*E→
      (i:ZMod p)⁻¹-(j:ZMod p)⁻¹≠(t:ZMod p)*(E:ZMod p)⁻¹)
    (hF:∀ x∈F,0 < x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hMass:gridNumerator E F≤2*E)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hT:∀ d∈D,T d⊆R\D) (hFR:F⊆R\D)
    (hEq:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p)):
    B.card*(gridSubsetNumerators E F).card≤(shiftedDemandResidues R D w p).card := by
  classical
  let H:=gridSubsetNumerators E F
  let a:=fun d=>gridNumerator E (T d∩F)
  have hEp:E < p:=hK.trans_lt hp
  have hnum (S:Finset ℕ) (hS:S⊆F):gridNumerator E S≤2*E:=
    (Finset.sum_le_sum_of_subset hS).trans hMass
  have ha:∀ d∈B,a d≤2*E:=fun d _=>hnum _ Finset.inter_subset_right
  have hH:∀ h∈H,h≤2*E:=by
    intro h hh
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hh
    exact hnum U (Finset.mem_powerset.mp hU)
  let P:Finset (ZMod p):=(B ×ˢ H).image (fun q:ℕ×ℕ=>(q.1:ZMod p)⁻¹+
      ((q.2:ZMod p)-(a q.1:ZMod p))*(E:ZMod p)⁻¹)
  have hr:P.card=B.card*H.card:=inverse_grid_separated_product p K E (2*E) B H a hE hK hp (by omega) hD ha hH (by intro i hi j hj hn t ht hb; exact hsep i hi j hj hn t ht (by omega))
  have hs:P⊆(shiftedDemandResidues R D w p).image (fun n:ℕ=>(n:ZMod p)):=by
    intro z hz
    obtain ⟨⟨d,h⟩,hdh,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hdB,hh⟩:=Finset.mem_product.mp hdh
    have hd:d∈D:=hBD hdB
    obtain ⟨U,hU,hrU⟩:=Finset.mem_image.mp hh
    change gridNumerator E U=h at hrU
    have hUF:U⊆F:=Finset.mem_powerset.mp hU
    have hgrid:=grid_inverse_sum p E (T d∩F) w hE hEp (fun x hx=>hF x (Finset.mem_inter.mp hx).2)
    have hu:=grid_inverse_sum p E U w hE hEp (fun x hx=>hF x (hUF hx))
    have hsum:(∑ x∈T d\F,w x)+(∑ x∈T d∩F,w x)=∑ x∈T d,w x:=by
      rw [←Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy=>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2))]
      congr 1
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have href:=hEq d hd
    rw [←hsum] at href
    push_cast at href
    rw [hw d hd] at href
    have hA:(((∑ x∈D,w x)+(∑ x∈T d\F,w x):ℕ):ZMod p)∈witnessAnchors p D F w T:=
      Finset.mem_image.mpr ⟨d,hd,rfl⟩
    have hB:((∑ x∈U,w x:ℕ):ZMod p)∈subsetWeights p F w:=
      Finset.mem_image.mpr ⟨U,hU,rfl⟩
    have hmem:=demand_anchor_sum_subset p R D F w T hT hFR (Finset.mem_add.mpr ⟨_,hA,_,hB,rfl⟩)
    have eq:(((∑ x∈D,w x)+(∑ x∈T d\F,w x):ℕ):ZMod p)+((∑ x∈U,w x:ℕ):ZMod p)=
        (d:ZMod p)⁻¹+((h:ZMod p)-(a d:ZMod p))*(E:ZMod p)⁻¹:=by
      rw [←hrU]
      dsimp [a]
      push_cast at hgrid hu ⊢
      linear_combination href - hgrid + hu
    rw [eq] at hmem
    exact hmem
  rw [←hr]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms inverse_grid_separated_subdemand_rank
end Erdos287
