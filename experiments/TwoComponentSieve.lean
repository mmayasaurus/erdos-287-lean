import ComponentImbalanceSum
open scoped BigOperators
/-- Any exact signed imbalance solution implies the gcd-style common
divisor condition; no need to search all signs. -/
theorem signed_sum_common_dvd {I : Type*} [Fintype I]
    (d : I→ℤ) (z : I→Bool) (m : ℤ) (h : ∀ i,m∣d i) :
    m∣∑ i,if z i then d i else -d i := by
  apply Finset.dvd_sum
  intro i hi
  by_cases hz:z i=true
  · simpa [hz] using h i
  · simpa [hz] using dvd_neg.mpr (h i)
#print axioms signed_sum_common_dvd
/-- A dominant imbalance separates the two possible residual intervals. -/
theorem dominant_imbalance_interval (a r t : ℤ) (H : ℤ)
    (hH : 0≤H) (ha : H<a) (hr1 : -H≤r) (hr2 : r≤H)
    (z : Bool) (he : t=(if z then a else -a)+r) :
    (z=true ∧ a-H≤t ∧ t≤a+H) ∨
      (z=false ∧ -a-H≤t ∧ t≤-a+H) := by
  cases z <;> simp_all <;> omega
#print axioms dominant_imbalance_interval
