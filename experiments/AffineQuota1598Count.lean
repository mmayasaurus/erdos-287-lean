import AffineQuota1598Witness
namespace Erdos287
open scoped BigOperators
/-- The count-zero reference itself misses the stronger odd-segment
step. This statement is arithmetic, the full exclusion is in the
quota proof. -/
theorem c1598_zero_count_reference_fails :
    ¬ (22497377864108980962:ℤ)∣(c1598D:ℤ)-c1598B := by decide +kernel

/-- The old step really is the gcd of the unrestricted adjacent
switch increments and surplus-reference offsets. -/
def c1598OldIncrements : List ℤ :=
  (List.range 35).map (fun n=>c1598W (n+16)-c1598W (n+17)) ++
  [c1598W 55-c1598W 56,c1598W 56-c1598W 57,
   c1598W 63-c1598W 64,c1598W 64-c1598W 65,
   c1598W 75-c1598W 76,c1598W 76-c1598W 77,
   c1598W 85-c1598W 86,c1598W 86-c1598W 87,
   c1598W 91-c1598W 92,c1598W 92-c1598W 93,c1598W 93-c1598W 94,c1598W 94-c1598W 95] ++
  [c1598W 50-c1598W 95,c1598W 57-c1598W 95,c1598W 65-c1598W 95,
   c1598W 69-c1598W 95,c1598W 77-c1598W 95,c1598W 81-c1598W 95,c1598W 87-c1598W 95]
theorem c1598_old_gcd_exact :
    c1598OldIncrements.foldl (fun a b=>Int.gcd a b) 0 = c1598OldStep := by decide +kernel
#print axioms c1598_zero_count_reference_fails
#print axioms c1598_old_gcd_exact
end Erdos287
