import CompactReflectionIntersection
import CompactDemandReflection
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reflected_demand_zmod_rank (p:ℕ) [Fact p.Prime]
    (R D:Finset ℕ) (w:ℕ→ℕ) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    ((D.image (fun d:ℕ=>(d:ZMod p)⁻¹))∪
      (D.image (fun d:ℕ=>(demandCentre R D w:ZMod p)-(d:ZMod p)⁻¹))).card
      ≤ (shiftedDemandResidues R D w p).card := by
  classical
  have hp:0 < p := (Fact.out : p.Prime).pos
  let B:=shiftedDemandResidues R D w p
  let c:=demandCentre R D w
  let U:Finset (ZMod p):=(D.image (fun d:ℕ=>(d:ZMod p)⁻¹))∪
    (D.image (fun d:ℕ=>(c:ZMod p)-(d:ZMod p)⁻¹))
  have hs:U⊆B.image (fun n:ℕ=>(n:ZMod p)):=by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · obtain ⟨d,hd,he⟩:=Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨w d%p,demand_single_residue_mem R D w p hD hbad hmin d hd,?_⟩
      rw [ZMod.natCast_mod,hw d hd,he]
    · obtain ⟨d,hd,he⟩:=Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨demandReflect p c (w d%p),shifted_reflect_mem R D w p hp hD _
        (demand_single_residue_mem R D w p hD hbad hmin d hd),?_⟩
      have hh:=congrArg (fun n:ℕ=>(n:ZMod p)) (demand_reflect_mod p c (w d%p) hp (Nat.mod_lt _ hp))
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod] at hh
      rw [hw d hd] at hh
      rw [←he]
      exact eq_sub_of_add_eq (by simpa [add_comm] using hh)
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem inverse_reflection_uniform (p K k:ℕ) [Fact p.Prime] (D:Finset ℕ)
    (hp:2*K^3 < p) (hD:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (c:ZMod p) :
    (2*D.card-((D.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      (D.image (fun i:ℕ=>c-(i:ZMod p)⁻¹))).card)^k≤(k+1)^(k*2^k)*K^4 := by
  classical
  let F:ℕ→ZMod p:=fun i=>(i:ZMod p)⁻¹
  let A:=D.image F
  let B:=D.image (fun i=>c-F i)
  change (2*D.card-(A∪B).card)^k≤_
  by_cases h:Disjoint A B
  · have hKp:K < p:=by nlinarith [Nat.le_mul_self K, (Fact.out : p.Prime).pos]
    have hi:Set.InjOn F D:=by
      intro i hi j hj he
      have hh:=congrArg ZMod.val (inv_injective he)
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hD i hi).2.trans_lt hKp),Nat.mod_eq_of_lt ((hD j hj).2.trans_lt hKp)] at hh
      exact hh
    have hj:Set.InjOn (fun i=>c-F i) D:=by
      intro i hi' j hj' he
      exact hi hi' hj' (sub_right_inj.mp he)
    have ha:A.card=D.card:=Finset.card_image_of_injOn hi
    have hb:B.card=D.card:=Finset.card_image_of_injOn hj
    rw [Finset.card_union_of_disjoint h,ha,hb,show 2*D.card-(D.card+D.card)=0 by omega,zero_pow hk.ne']
    exact Nat.zero_le _
  · obtain ⟨r,hrA,hrB⟩:=Finset.not_disjoint_iff.mp h
    obtain ⟨l,hl,hlr⟩:=Finset.mem_image.mp hrA
    obtain ⟨n,hn,hnr⟩:=Finset.mem_image.mp hrB
    have hc:c=F l+F n:=by rw [hlr,←hnr];ring
    have hu:=inverse_reflection_union_lower p K l n D (hD l hl).1 (hD n hn).1 (hD l hl).2 (hD n hn).2 hp hD c hc
    change 2*D.card≤(A∪B).card+((l*n)^2).divisors.card at hu
    have he:2*D.card-(A∪B).card≤((l*n)^2).divisors.card:=by omega
    have hpos:0 < (l*n)^2:=pow_pos (Nat.mul_pos (hD l hl).1 (hD n hn).1) _
    have hbound:(l*n)^2≤K^4:=by
      calc
        _≤(K*K)^2:=Nat.pow_le_pow_left (Nat.mul_le_mul (hD l hl).2 (hD n hn).2) _
        _=K^4:=by ring
    exact (Nat.pow_le_pow_left he k).trans ((divisor_power_budget _ k hpos hk).trans (Nat.mul_le_mul_left _ hbound))

theorem inverse_demand_uniform (p K k:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hp:2*K^3 < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    (2*D.card-(shiftedDemandResidues R D w p).card)^k≤(k+1)^(k*2^k)*K^4 := by
  have hr:=reflected_demand_zmod_rank p R D w hD hbad hmin hw
  have hu:=inverse_reflection_uniform p K k D hp hK hk (demandCentre R D w:ZMod p)
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hr _) k).trans hu

#print axioms reflected_demand_zmod_rank
#print axioms inverse_reflection_uniform
#print axioms inverse_demand_uniform
end Erdos287
