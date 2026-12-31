import CompactReflectionBalanced
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_pair_not_zero (p K i j:ℕ) [Fact p.Prime]
    (hp:2*K < p) (hi:0 < i) (hj:0 < j) (hib:i≤K) (hjb:j≤K):
    (i:ZMod p)⁻¹+(j:ZMod p)⁻¹≠0 := by
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro h
    have hh: p∣x:=(ZMod.natCast_eq_zero_iff x p).mp h
    have hle:=Nat.le_of_dvd hx hh
    omega
  intro he
  field_simp [unit i hi hib,unit j hj hjb] at he
  have hz:((i+j:ℕ):ZMod p)=0:=by push_cast; linear_combination he
  have hd: p∣i+j:=(ZMod.natCast_eq_zero_iff (i+j) p).mp hz
  have hl:=Nat.le_of_dvd (show 0 < i+j by omega) hd
  omega

theorem inverse_reflection_zero_disjoint (p K:ℕ) [Fact p.Prime] (D:Finset ℕ)
    (hp:2*K < p) (hD:∀ i∈D,0 < i ∧ i≤K):
    2*D.card=((D.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      (D.image (fun i:ℕ=> -(i:ZMod p)⁻¹))).card := by
  classical
  let F:ℕ→ZMod p:=fun i=>(i:ZMod p)⁻¹
  let A:=D.image F
  let B:=D.image (fun i=> -F i)
  have hKp:K < p:=by omega
  have hi:Set.InjOn F D:=by
    intro i hi j hj he
    have hh:=congrArg ZMod.val (inv_injective he)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hD i hi).2.trans_lt hKp),Nat.mod_eq_of_lt ((hD j hj).2.trans_lt hKp)] at hh
    exact hh
  have hj:Set.InjOn (fun i=> - F i) D:=by
    intro i hi' j hj' he
    exact hi hi' hj' (neg_injective he)
  have hd:Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro r hrA hrB
    obtain ⟨i,hi,hir⟩:=Finset.mem_image.mp hrA
    obtain ⟨j,hj,hjr⟩:=Finset.mem_image.mp hrB
    have hz:F i+F j=0:=by rw [hir,←hjr]; ring
    exact inverse_pair_not_zero p K i j hp (hD i hi).1 (hD j hj).1 (hD i hi).2 (hD j hj).2 hz
  change 2*D.card=(A∪B).card
  rw [Finset.card_union_of_disjoint hd,show A.card=D.card from Finset.card_image_of_injOn hi,
      show B.card=D.card from Finset.card_image_of_injOn hj]
  omega

theorem inverse_demand_balanced_all_centres (p K k:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hK0:0 < K) (hp:2*K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    (2*D.card-(shiftedDemandResidues R D w p).card)^k
      ≤(2*(2*(6*K/(Nat.sqrt (p/K)))+1))^k*((k+1)^(k*2^k)*(25*K*p)) := by
  by_cases hc:(demandCentre R D w:ZMod p)=0
  · have hr:=reflected_demand_zmod_rank p R D w hD hbad hmin hw
    rw [hc] at hr
    simp only [zero_sub] at hr
    have he:=inverse_reflection_zero_disjoint p K D hp hK
    rw [←he] at hr
    rw [Nat.sub_eq_zero_of_le hr,zero_pow hk.ne']
    exact Nat.zero_le _
  · exact inverse_demand_balanced p K k R D w hK0 (by omega) hK hk hD hc hbad hmin hw

#print axioms inverse_pair_not_zero
#print axioms inverse_reflection_zero_disjoint
#print axioms inverse_demand_balanced_all_centres
end Erdos287
