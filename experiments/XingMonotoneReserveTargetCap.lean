import XingMonotoneReserveMassCap
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If the remaining pool mass is too small, no exact monotone
grid insertion can reach the target. This is an obstruction to
the reserve method, not to the entire conjecture. -/
theorem xing_monotone_reserve_target_cap (A T U P I:Finset ℕ) (M K:ℕ)
    (p e H:ℕ→ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K)
    (hcap:(∑ n∈A,(1:ℚ)/n)+(∑ n∈P.filter (fun n=>∀ i∈I,¬p i^e i∣n),(1:ℚ)/n)<1):
    (∑ n∈A∪T,(1:ℚ)/n)≠1 := by
  have h:=xing_monotone_reserve_mass_cap A T U P I M K p e H hA hT hd hpool hU hp hgrid
  rw [Finset.sum_union hd]
  linarith
#print axioms xing_monotone_reserve_target_cap
end
end Erdos287
