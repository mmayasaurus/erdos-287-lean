import SignedImbalanceDecoder
open scoped BigOperators
/-! Independent complementary components combine as a signed subset-sum
of their imbalances; neutral components need no remaining variable. -/
theorem imbalance_sum_identity {ι : Type*} [Fintype ι] (A C : ι→ℤ) (z : ι→Bool)
    (B : ℤ) :
    2*((B+∑ i,if z i then A i else C i-A i)-B)-∑ i,C i =
      ∑ i,if z i then (2*A i-C i) else -(2*A i-C i) := by
  rw [add_sub_cancel_left,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases z i <;> simp <;> ring
#print axioms imbalance_sum_identity
theorem imbalance_target_iff {ι : Type*} [Fintype ι] (A C : ι→ℤ) (z : ι→Bool)
    (B D : ℤ) :
    D=B+(∑ i,if z i then A i else C i-A i) ↔
      2*(D-B)-∑ i,C i=∑ i,if z i then (2*A i-C i) else -(2*A i-C i) := by
  have h := imbalance_sum_identity A C z B
  constructor
  · intro he
    rw [he]
    exact h
  · intro he
    omega
#print axioms imbalance_target_iff
theorem neutral_component_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι→ℤ) (z : ι→Bool) (a : ι) (ha : d a=0) :
    (∑ i,if z i then d i else -d i)=
      ∑ i,if (if i=a then !z i else z i) then d i else -d i := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i=a
  · subst i; simp [ha]
  · simp [h]
#print axioms neutral_component_flip
