import CompactDemandAnchorDifference
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_two_shift_rank (p K e:ℕ) [Fact p.Prime] (A B:Finset ℕ)
    (he:0 < e) (heb:e≤K) (hp:2*K^2 < p)
    (hA:∀ i∈A,0 < i ∧ i≤K) (hB:∀ i∈B,0 < i ∧ i≤K):
    A.card+B.card≤((A.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      B.image (fun j:ℕ=>(j:ZMod p)⁻¹-(e:ZMod p)⁻¹)).card+(e^2).divisors.card := by
  classical
  let F:ℕ→ZMod p:=fun i:ℕ=>(i:ZMod p)⁻¹
  let G:ℕ→ZMod p:=fun j=>F j-F e
  let I:=A.image F
  let J:=B.image G
  let C:=B.filter (fun j=>G j∈I)
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K]
  have hinj (i j:ℕ) (hi:i≤K) (hj:j≤K) (hh:F i=F j):i=j:=by
    have hh:=congrArg ZMod.val (inv_injective hh)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans_lt hKp),Nat.mod_eq_of_lt (hj.trans_lt hKp)] at hh
    exact hh
  have hI:I.card=A.card:=Finset.card_image_of_injOn (fun i hi j hj hh=>hinj i j (hA i hi).2 (hA j hj).2 hh)
  have hG:Set.InjOn G B:=by
    intro i hi j hj hh
    apply hinj i j (hB i hi).2 (hB j hj).2
    exact sub_left_inj.mp hh
  have hJ:J.card=B.card:=Finset.card_image_of_injOn hG
  have hC:C.image G=I∩J:=by
    ext r
    simp only [C,Finset.mem_image,Finset.mem_filter,Finset.mem_inter,J]
    constructor
    · rintro ⟨j,⟨hj,hI⟩,rfl⟩
      exact ⟨hI,j,hj,rfl⟩
    · rintro ⟨hr,j,hj,rfl⟩
      exact ⟨j,⟨hj,hr⟩,rfl⟩
  have hCc:(I∩J).card=C.card:=by
    rw [←hC,Finset.card_image_of_injOn (hG.mono (Finset.filter_subset _ _))]
  have hbound:C.card≤(e^2).divisors.card:=by
    apply reciprocal_difference_divisor_bound C e he
    intro j hj
    obtain ⟨hj,hjI⟩:=Finset.mem_filter.mp hj
    obtain ⟨i,hi,hei⟩:=Finset.mem_image.mp hjI
    have hdiff:F j-F i=F e:=by rw [hei];dsimp [G];ring
    exact ⟨i,(hB j hj).1,(hA i hi).1,
      inverse_difference_rigidity p K j i e (hB j hj).1 (hA i hi).1 he (hB j hj).2 (hA i hi).2 heb hp hdiff⟩
  have hu:=Finset.card_union_add_card_inter I J
  change A.card+B.card≤(I∪J).card+_
  omega

theorem inverse_two_shift_uniform (p K e k:ℕ) [Fact p.Prime] (A B:Finset ℕ)
    (he:0 < e) (heb:e≤K) (hp:2*K^2 < p) (hk:0 < k)
    (hA:∀ i∈A,0 < i ∧ i≤K) (hB:∀ i∈B,0 < i ∧ i≤K):
    (A.card+B.card-((A.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      B.image (fun j:ℕ=>(j:ZMod p)⁻¹-(e:ZMod p)⁻¹)).card)^k
      ≤(k+1)^(k*2^k)*K^2 := by
  have h:=inverse_two_shift_rank p K e A B he heb hp hA hB
  have h' : A.card+B.card-((A.image (fun i:ℕ=>(i:ZMod p)⁻¹))∪
      B.image (fun j:ℕ=>(j:ZMod p)⁻¹-(e:ZMod p)⁻¹)).card≤(e^2).divisors.card:=by omega
  exact (Nat.pow_le_pow_left h' k).trans ((divisor_power_budget _ k (pow_pos he _) hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left heb 2)))

#print axioms inverse_two_shift_rank
#print axioms inverse_two_shift_uniform
end Erdos287
