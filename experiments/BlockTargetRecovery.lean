import BlockPeeling
import Mathlib.Tactic
open scoped BigOperators
/-! A target either fails an exact divisibility check or determines
the unique possible local mask, provided the block menu is injective. -/
theorem target_block_necessary {ι : Type*} [DecidableEq ι] (S G : Finset ι)
    (a : ι→ℚ) (w : ι→ℤ) (q : ℤ) (scale target : ℚ) (t : ℤ)
    (x : ι→Bool) (hG : G⊆S)
    (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
    (hout : ∀ i∈S\G,q∣w i)
    (ht : (t:ℚ)=scale*target)
    (he : (∑ i∈S,if x i then a i else 0)=target) :
    blockResidue G w q x=t%q := by
  have hmap : ((∑ i∈S,if x i then w i else 0:ℤ):ℚ)=scale*(∑ i∈S,if x i then a i else 0) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x i=true <;> simp [h,hscale i hi]
  have hsum : (∑ i∈S,if x i then w i else 0)=t := by
    exact_mod_cast (show ((∑ i∈S,if x i then w i else 0:ℤ):ℚ)=(t:ℚ) by rw [hmap,he,ht])
  have hs := Finset.sum_sdiff hG (f:=fun i=>if x i then w i else 0)
  have hd : q∣∑ i∈S\G,if x i then w i else 0 := by
    apply Finset.dvd_sum
    intro i hi
    split_ifs <;> simp [hout i hi]
  rw [hsum] at hs
  have hm := congrArg (fun z:ℤ=>z%q) hs
  rw [Int.add_emod,Int.emod_eq_zero_of_dvd hd,zero_add,Int.emod_emod] at hm
  exact hm
theorem target_block_recover {ι : Type*} [DecidableEq ι] (S G : Finset ι)
    (a : ι→ℚ) (w : ι→ℤ) (q : ℤ) (scale target : ℚ) (t : ℤ)
    (x y : ι→Bool) (hG : G⊆S)
    (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
    (hout : ∀ i∈S\G,q∣w i) (hdecode : blockDecodes G w q)
    (ht : (t:ℚ)=scale*target)
    (he : (∑ i∈S,if x i then a i else 0)=target)
    (hy : blockResidue G w q y=t%q) :
    (∀ i∈G,x i=y i) ∧
      (∑ i∈S\G,if x i then a i else 0)=target-∑ i∈G,if y i then a i else 0 := by
  have h := target_block_necessary S G a w q scale target t x hG hscale hout ht he
  have hg := hdecode x y (h.trans hy.symm)
  refine ⟨hg,?_⟩
  have hs := Finset.sum_sdiff hG (f:=fun i=>if x i then a i else 0)
  have hloc : (∑ i∈G,if x i then a i else 0)=∑ i∈G,if y i then a i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg i hi]
  rw [he,hloc] at hs
  linarith
#print axioms target_block_recover
theorem target_nonintegral_reject {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι→ℚ) (w : ι→ℤ) (scale target : ℚ)
    (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
    (hbad : ¬∃ t : ℤ,(t:ℚ)=scale*target) :
    ∀ x : ι→Bool,(∑ i∈S,if x i then a i else 0)≠target := by
  intro x he
  apply hbad
  refine ⟨∑ i∈S,if x i then w i else 0,?_⟩
  push_cast
  rw [←he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i=true <;> simp [h,hscale i hi]
theorem target_residue_reject {ι : Type*} [DecidableEq ι] (S G : Finset ι)
    (a : ι→ℚ) (w : ι→ℤ) (q : ℤ) (scale target : ℚ) (t : ℤ)
    (hG : G⊆S)
    (hscale : ∀ i∈S,(w i:ℚ)=scale*a i)
    (hout : ∀ i∈S\G,q∣w i)
    (ht : (t:ℚ)=scale*target)
    (hbad : ∀ x : ι→Bool,blockResidue G w q x≠t%q) :
    ∀ x : ι→Bool,(∑ i∈S,if x i then a i else 0)≠target := by
  intro x he
  exact hbad x (target_block_necessary S G a w q scale target t x hG hscale hout ht he)
#print axioms target_nonintegral_reject
#print axioms target_residue_reject
