import CompensationDeficit
import Mathlib.Tactic
open scoped BigOperators
/-! Adjacent pairs: baseline selects the larger denominator unless
the smaller is forced. Retaining the smaller instead pays the exact
difference; retaining it additionally pays its full reciprocal. -/
theorem pair_switch_increment (a b : ℚ) (ha : 0≤a) (hb : 0≤b) (hab : b≤a)
    (x y : Bool) (h : x=true ∨ y=true) :
    b+(if x then a-b else 0)≤(if x then a else 0)+(if y then b else 0) := by
  cases x <;> cases y <;> simp_all <;> linarith
theorem pair_forced_increment (a b : ℚ) (x y : Bool) (h : y=true) :
    b+(if x then a else 0)=(if x then a else 0)+(if y then b else 0) := by
  simp [h,add_comm]
theorem pair_family_increment {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι→ℚ) (x y forced : ι→Bool)
    (ha : ∀ i∈S,0≤a i) (hb : ∀ i∈S,0≤b i)
    (hab : ∀ i∈S,b i≤a i)
    (hg : ∀ i∈S,x i=true ∨ y i=true)
    (hf : ∀ i∈S,forced i=true→y i=true) :
    (∑ i∈S,b i)+(∑ i∈S,if x i then (if forced i then a i else a i-b i) else 0)≤
      ∑ i∈S,((if x i then a i else 0)+(if y i then b i else 0)) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : forced i=true
  · simpa [h] using (pair_forced_increment (a i) (b i) (x i) (y i) (hf i hi h)).le
  · simpa [h] using pair_switch_increment (a i) (b i) (ha i hi) (hb i hi) (hab i hi) (x i) (y i) (hg i hi)
#print axioms pair_family_increment
theorem forced_mate_example (x y z w : Bool)
    (h3 : y=true) (h2 : x=true) (h4 : z=true) :
    1 < (if x then (1:ℚ)/2 else 0)+(if y then 1/3 else 0)+
        (if z then 1/4 else 0)+(if w then 1/5 else 0) := by
  cases w <;> norm_num [h2,h3,h4]
#print axioms forced_mate_example
