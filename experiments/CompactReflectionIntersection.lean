import CompactReflectionCollisionBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The overlap of inverse weights with their reflected image is
bounded by an exact rational-pair divisor count. -/
theorem inverse_reflection_intersection (p K l n:ℕ) [Fact p.Prime]
    (A:Finset ℕ) (hl:0 < l) (hn:0 < n) (hlb:l≤K) (hnb:n≤K) (hp:2*K^3 < p)
    (hA:∀ i∈A,0 < i ∧ i≤K)
    (c:ZMod p) (hc:c=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    ((A.image (fun i:ℕ =>(i:ZMod p)⁻¹))∩
      (A.image (fun i:ℕ =>c-(i:ZMod p)⁻¹))).card≤((l*n)^2).divisors.card := by
  classical
  let F:ℕ→ZMod p := fun i:ℕ =>(i:ZMod p)⁻¹
  let C:=A.filter (fun i=>∃ j∈A,F i+F j=c)
  have he:(A.image F)∩(A.image (fun i=>c-F i))=C.image F:=by
    ext r
    simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_filter,C]
    constructor
    · rintro ⟨⟨i,hi,hir⟩,j,hj,hjr⟩
      refine ⟨i,⟨hi,j,hj,?_⟩,hir⟩
      rw [hir,←hjr]
      ring
    · rintro ⟨i,⟨hi,j,hj,hij⟩,rfl⟩
      refine ⟨⟨i,hi,rfl⟩,j,hj,?_⟩
      rw [←hij]
      ring
  change ((A.image F)∩(A.image (fun i=>c-F i))).card≤_
  rw [he]
  apply Finset.card_image_le.trans
  apply inverse_collision_budget p K l n C hl hn hlb hnb hp
  intro i hi
  obtain ⟨hiA,j,hj,hij⟩:=Finset.mem_filter.mp hi
  refine ⟨j,(hA i hiA).1,(hA i hiA).2,(hA j hj).1,(hA j hj).2,?_⟩
  exact hij.trans hc

theorem inverse_reflection_union_lower (p K l n:ℕ) [Fact p.Prime]
    (A:Finset ℕ) (hl:0 < l) (hn:0 < n) (hlb:l≤K) (hnb:n≤K) (hp:2*K^3 < p)
    (hA:∀ i∈A,0 < i ∧ i≤K) (c:ZMod p) (hc:c=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    2*A.card≤((A.image (fun i:ℕ =>(i:ZMod p)⁻¹))∪
      (A.image (fun i:ℕ =>c-(i:ZMod p)⁻¹))).card+((l*n)^2).divisors.card := by
  classical
  let F:ℕ→ZMod p:=fun i:ℕ =>(i:ZMod p)⁻¹
  have hK:0 < K:=by omega
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K]
  have hinj:Set.InjOn F A:=by
    intro i hi j hj he
    have he':(i:ZMod p)=(j:ZMod p):=inv_injective he
    have hh:=congrArg ZMod.val he'
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hA i hi).2.trans_lt hKp),Nat.mod_eq_of_lt ((hA j hj).2.trans_lt hKp)] at hh
    exact hh
  have hinj2:Set.InjOn (fun i=>c-F i) A:=by
    intro i hi j hj he
    apply hinj hi hj
    exact (sub_right_inj.mp he)
  have hi:=inverse_reflection_intersection p K l n A hl hn hlb hnb hp hA c hc
  have hcard:=Finset.card_union_add_card_inter (A.image F) (A.image (fun i=>c-F i))
  rw [Finset.card_image_of_injOn hinj,Finset.card_image_of_injOn hinj2] at hcard
  change 2*A.card≤((A.image F)∪(A.image (fun i=>c-F i))).card+_
  change ((A.image F)∩(A.image (fun i=>c-F i))).card≤_ at hi
  omega
#print axioms inverse_reflection_intersection
#print axioms inverse_reflection_union_lower
end Erdos287
