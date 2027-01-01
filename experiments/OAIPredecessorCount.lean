import OAIResidueStep
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The predecessor relation in the numerator descent is controlled by
divisors of a shifted integer. This is the finite combinatorial core of
the exceptional-set estimate in OpenAI's short Egyptian fractions paper. -/
theorem oai_predecessor_count (U E T:Finset ℕ) (Q:ℕ)
    (hQ:0<Q) (hT:∀ t∈T,0<t) :
    ((U.product (T.product E)).filter
      (fun x=>0<x.1 ∧ x.2.2=oaiRemainder x.1 Q x.2.1)).card≤
      ∑ t∈T,∑ h∈E,((Q*t+h).divisors.filter fun u=>u∈U).card := by
  classical
  let A:= (U.product (T.product E)).filter
      (fun x=>0<x.1 ∧ x.2.2=oaiRemainder x.1 Q x.2.1)
  let f:ℕ×(ℕ×ℕ)→ℕ×ℕ:=Prod.snd
  have hsub:A.image f⊆T.product E:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have hf:∀ y∈T.product E,(A.filter fun x=>f x=y).card≤
      ((Q*y.1+y.2).divisors.filter fun u=>u∈U).card := by
    intro y hy
    let B:=A.filter fun x=>f x=y
    have hinj:Set.InjOn Prod.fst (↑B:Set (ℕ×(ℕ×ℕ))):=by
      intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hsub:B.image Prod.fst⊆(Q*y.1+y.2).divisors.filter fun u=>u∈U:=by
      intro u hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨hxA,hxy⟩:=Finset.mem_filter.mp hx
      obtain ⟨hxP,hx0,hxh⟩:=Finset.mem_filter.mp hxA
      obtain ⟨hxU,hxTE⟩:=Finset.mem_product.mp hxP
      obtain ⟨hxt,hxe⟩:=Finset.mem_product.mp hxTE
      obtain ⟨_,_,he⟩:=oai_remainder_range x.1 Q x.2.1 hx0 hQ (hT _ hxt)
      have hdiv:x.1∣Q*x.2.1+x.2.2:=⟨oaiCeiling x.1 Q x.2.1,by rw [hxh,←he]⟩
      change x.2=y at hxy
      rw [hxy] at hdiv
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,by
        have := hT y.1 (Finset.mem_product.mp hy).1
        positivity⟩,hxU⟩
    change B.card≤_
    rw [←Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hcard:∑ y∈T.product E,(A.filter (fun x=>f x=y)).card=A.card:=by
    rw [←Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion,Finset.mem_filter]
      constructor
      · rintro ⟨y,hy,hx,_⟩; exact hx
      · intro hx
        exact ⟨f x,hsub (Finset.mem_image_of_mem f hx),hx,rfl⟩
    · intro y hy z hz hne
      apply Finset.disjoint_left.mpr
      intro x hx hz
      exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hz).2)
  change A.card≤_
  rw [←hcard]
  rw [←Finset.sum_product (f:=fun y:ℕ×ℕ=>((Q*y.1+y.2).divisors.filter fun u=>u∈U).card)]
  exact Finset.sum_le_sum hf

#print axioms oai_predecessor_count
end Erdos287
