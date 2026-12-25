import Mathlib.Tactic
open scoped BigOperators
theorem generic_switch_transfer {ι : Type*} [Fintype ι]
    (fixed : ℚ) (a b : ι→ℚ) (D base : ℚ) (w : ι→ℤ) (x : ι→Bool)
    (hb : D*(fixed+∑ i,b i)=base)
    (hw : ∀ i,D*(a i-b i)=(w i:ℚ)) :
    D*(fixed+∑ i,if x i then a i else b i)=
      base+∑ i,if x i then (w i:ℚ) else 0 := by
  have ht (i : ι) : (if x i then a i else b i)=b i+(if x i then a i-b i else 0) := by
    split_ifs <;> ring
  have hs : (∑ i,if x i then a i else b i)=(∑ i,b i)+∑ i,if x i then a i-b i else 0 := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,hb,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using hw i
  · simp [hx]
#print axioms generic_switch_transfer
