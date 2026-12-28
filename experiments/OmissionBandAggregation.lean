import OmissionPoolMultiplicity
open scoped BigOperators
namespace Erdos287
/-- Distinct prime bands can use different multiplier pools.
The total number of represented omitted sites is controlled by
local omission rates, with only a fixed product multiplicity loss. -/
theorem multiband_omission_rate (I H:Finset ℕ) (E J:ℕ→Finset ℕ) (A W X k D:ℕ)
    (hA:0<A) (hW:1<W) (hX:X<W^(k+1))
    (hJ:∀ i∈I,∀ q∈J i,q.Prime∧W≤q)
    (hE:∀ i∈I,∀ s∈E i,∀ q∈J i,0<s*q∧s*q≤X)
    (hdis: (↑I:Set ℕ).PairwiseDisjoint J)
    (hlocal:∀ i∈I,D*((E i ×ˢ J i).image (fun z=>A*z.1*z.2)∩H).card≤
      ((E i ×ˢ J i).image (fun z=>A*z.1*z.2)).card):
    D*((I.biUnion (fun i=>(E i ×ˢ J i).image (fun z=>A*z.1*z.2)))∩H).card≤
      k*(I.biUnion (fun i=>(E i ×ˢ J i).image (fun z=>A*z.1*z.2))).card := by
  classical
  let f:ℕ×ℕ→ℕ:=fun z=>A*z.1*z.2
  let P:=I.biUnion (fun i=>E i ×ˢ J i)
  let S:=I.biUnion (fun i=>(E i ×ˢ J i).image f)
  have hS:S=P.image f:=by
    ext y
    simp only [S,P,Finset.mem_biUnion,Finset.mem_image]
    aesop
  have hP:P⊆(I.biUnion E) ×ˢ (I.biUnion J):=by
    intro z hz
    obtain ⟨i,hi,hzi⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨hs,hq⟩:=Finset.mem_product.mp hzi
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,hs⟩,Finset.mem_biUnion.mpr ⟨i,hi,hq⟩⟩
  have hcard:P.card≤k*S.card:=by
    rw [hS,Finset.card_eq_sum_card_image f P]
    -- avoid rewriting the occurrence of P.card inside the bound
    calc
      _≤∑ y∈P.image f,k:=by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
        obtain ⟨i,hi,hzi⟩:=Finset.mem_biUnion.mp hz
        obtain ⟨hs,hq⟩:=Finset.mem_product.mp hzi
        have hprod:=hE i hi z.1 hs z.2 hq
        refine le_trans (Finset.card_le_card (t:=(((I.biUnion E) ×ˢ (I.biUnion J)).filter (fun a=>a.1*a.2=z.1*z.2))) ?_) ?_
        · intro a ha
          obtain ⟨hap,he⟩:=Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hP hap,Nat.eq_of_mul_eq_mul_left hA (by simpa [f,mul_assoc] using he)⟩
        · apply product_column_fiber_bound _ _ W X k _ hW ?_ hprod.1 hprod.2 hX
          intro q hq
          obtain ⟨t,ht,hqt⟩:=Finset.mem_biUnion.mp hq
          exact hJ t ht q hqt
      _=_:=by simp [Nat.mul_comm]
  have hsum:∑ i∈I,((E i ×ˢ J i).image f).card≤P.card:=by
    rw [Finset.card_biUnion]
    · exact Finset.sum_le_sum (fun i hi=>Finset.card_image_le)
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro z hzi hzj
      exact Finset.disjoint_left.mp (hdis hi hj hij) (Finset.mem_product.mp hzi).2 (Finset.mem_product.mp hzj).2
  have hSH:S∩H=I.biUnion (fun i=>(E i ×ˢ J i).image f∩H):=by
    ext d
    simp only [S,Finset.mem_inter,Finset.mem_biUnion]
    aesop
  change D*(S∩H).card≤k*S.card
  calc
    _≤D*∑ i∈I,((E i ×ˢ J i).image f∩H).card:=by
      rw [hSH]
      exact Nat.mul_le_mul_left D Finset.card_biUnion_le
    _=∑ i∈I,D*((E i ×ˢ J i).image f∩H).card:=Finset.mul_sum _ _ _
    _≤∑ i∈I,((E i ×ˢ J i).image f).card:=Finset.sum_le_sum hlocal
    _≤P.card:=hsum
    _≤k*S.card:=hcard
#print axioms multiband_omission_rate
end Erdos287
