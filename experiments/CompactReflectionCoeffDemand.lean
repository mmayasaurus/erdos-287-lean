import CompactReflectionCoeffUniform
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_reflection_coeff_uniform (p K B W k:ℕ) [Fact p.Prime] (D:Finset ℕ)
    (hp:K < p) (hD:∀ i∈D,0 < i ∧ i≤K)
    (c:ZMod p) (hc:c≠0) (hB:0 < B) (hBp:B < p)
    (hW:0 < W) (hcover:p≤B*W) (hk:0 < k) :
    (2*D.card-((D.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      (D.image (fun i:ℕ=>c-(i:ZMod p)⁻¹))).card)^k
      ≤(2*(2*((W*K^2+2*B*K)/p)+1))^k*
        ((k+1)^(k*2^k)*(B^2+W*(W*K^2+2*B*K))) := by
  classical
  let F:ℕ→ZMod p:=fun i=>(i:ZMod p)⁻¹
  let A:=D.image F
  let Q:=D.image (fun i=>c-F i)
  let C:=D.filter (fun i=>∃ j∈D,F i+F j=c)
  have hi:Set.InjOn F D:=by
    intro i hi j hj he
    have hh:=congrArg ZMod.val (inv_injective he)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hD i hi).2.trans_lt hp),Nat.mod_eq_of_lt ((hD j hj).2.trans_lt hp)] at hh
    exact hh
  have hj:Set.InjOn (fun i=>c-F i) D:=by
    intro i hi' j hj' he
    exact hi hi' hj' (sub_right_inj.mp he)
  have hEq:A∩Q=C.image F:=by
    ext r
    simp only [A,Q,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,C]
    constructor
    · rintro ⟨⟨i,hi,hir⟩,j,hj,hjr⟩
      refine ⟨i,⟨hi,j,hj,?_⟩,hir⟩
      rw [hir,←hjr]
      ring
    · rintro ⟨i,⟨hi,j,hj,hij⟩,rfl⟩
      refine ⟨⟨i,hi,rfl⟩,j,hj,?_⟩
      rw [←hij]
      ring
  have hcard:=Finset.card_union_add_card_inter A Q
  rw [show A.card=D.card from Finset.card_image_of_injOn hi,
      show Q.card=D.card from Finset.card_image_of_injOn hj,hEq] at hcard
  have hle:(C.image F).card≤C.card:=Finset.card_image_le
  have hdiff:2*D.card-(A∪Q).card≤C.card:=by omega
  have hbudget:=inverse_coeff_uniform p K B W k C hp c hc hB hBp hW hcover hk (by
    intro i hi
    obtain ⟨hiD,j,hjD,he⟩:=Finset.mem_filter.mp hi
    exact ⟨j,(hD i hiD).1,(hD i hiD).2,(hD j hjD).1,(hD j hjD).2,he⟩)
  exact (Nat.pow_le_pow_left hdiff k).trans hbudget

theorem inverse_demand_coeff_uniform (p K B W k:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hp:K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hB:0 < B) (hBp:B < p) (hW:0 < W) (hcover:p≤B*W) (hk:0 < k)
    (hD:D⊆R) (hc:(demandCentre R D w:ZMod p)≠0)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    (2*D.card-(shiftedDemandResidues R D w p).card)^k
      ≤(2*(2*((W*K^2+2*B*K)/p)+1))^k*
        ((k+1)^(k*2^k)*(B^2+W*(W*K^2+2*B*K))) := by
  have hr:=reflected_demand_zmod_rank p R D w hD hbad hmin hw
  have hu:=inverse_reflection_coeff_uniform p K B W k D hp hK _ hc hB hBp hW hcover hk
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hr _) k).trans hu

#print axioms inverse_reflection_coeff_uniform
#print axioms inverse_demand_coeff_uniform
end Erdos287
