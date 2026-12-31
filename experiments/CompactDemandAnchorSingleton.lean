import CompactDemandAnchorRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_demand_anchor_singleton (p K e:ℕ) [Fact p.Prime]
    (D:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (he:0 < e) (heb:e≤K) (hp:2*K^2 < p)
    (hD:∀ d∈D,0 < d ∧ d≤K)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hwe:(w e:ZMod p)=(e:ZMod p)⁻¹)
    (hT:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p)):
    D.card≤(witnessAnchors p D {e} w T).card+(e^2).divisors.card := by
  classical
  let A:=D.filter (fun d=>e∉T d)
  let B:=D.filter (fun d=>e∈T d)
  have H: A.card+B.card=D.card:=by
    have hu:A∪B=D:=by
      ext d
      simp only [A,B,Finset.mem_union,Finset.mem_filter]
      tauto
    have hd:Disjoint A B:=Finset.disjoint_left.mpr (fun d ha hb=>(Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    rw [←hu,Finset.card_union_of_disjoint hd]
  have hs:(A.image (fun i:ℕ=>(i:ZMod p)⁻¹)∪
      B.image (fun j:ℕ=>(j:ZMod p)⁻¹-(e:ZMod p)⁻¹)) ⊆ witnessAnchors p D {e} w T:=by
    intro r hr
    rcases Finset.mem_union.mp hr with hr|hr
    · obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
      obtain ⟨hd,hn⟩:=Finset.mem_filter.mp hd
      refine Finset.mem_image.mpr ⟨d,hd,?_⟩
      have eq:T d\{e}=T d:=by
        ext x
        simp only [Finset.mem_sdiff,Finset.mem_singleton]
        constructor
        · exact fun h=>h.1
        · intro hx
          exact ⟨hx,fun h=>hn (h▸hx)⟩
      rw [eq,hT d hd,hw d hd]
    · obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
      obtain ⟨hd,hy⟩:=Finset.mem_filter.mp hd
      refine Finset.mem_image.mpr ⟨d,hd,?_⟩
      have eq:T d\{e}=(T d).erase e:=by ext x; simp [and_comm]
      have ht:=hT d hd
      rw [←Finset.sum_erase_add _ _ hy] at ht
      rw [eq]
      push_cast at ht ⊢
      rw [←hw d hd,←hwe]
      linear_combination ht
  have hr:=inverse_two_shift_rank p K e A B he heb hp
    (fun i hi=>hD i (Finset.mem_filter.mp hi).1) (fun i hi=>hD i (Finset.mem_filter.mp hi).1)
  rw [H] at hr
  exact hr.trans (Nat.add_le_add_right (Finset.card_le_card hs) _)

#print axioms inverse_demand_anchor_singleton
end Erdos287
