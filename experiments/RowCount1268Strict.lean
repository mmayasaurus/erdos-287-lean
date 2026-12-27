import RowCount1268Witness
open scoped BigOperators
namespace Erdos287
-- Actual compatible count-31 phase3 mask, used to see that the
-- old union step loses one bit of arithmetic information.
def c1268Count31Phase3 : Finset ℕ :=
  {12,14,16,18,20,22,24,26,28,30,32,34,36,38,39,40,42,44,45,46,48,50,52,54,56,58,60,62,64,66,68}

/-- One actual mask from each row phase, both with 31 terms, exhibits
the half-step difference after their individual arithmetic restrictions
are merged. -/
theorem c1268_count31_distinct_phases :
    c1268Count31Phase3.card=31 ∧ c1268High4.card=31 ∧
    c1268Count31Phase3∩c1268Row=c1268Row3 ∧
    c1268High4∩c1268Row=c1268Row4 ∧
    Disjoint c1268Count31Phase3 c1268H ∧ Disjoint c1268High4 c1268H ∧
    (∀ n∈Finset.Ico 12 68,n∈c1268Count31Phase3∨n+1∈c1268Count31Phase3) ∧
    (13:ℤ)∣c1268Num c1268Count31Phase3 ∧ (13:ℤ)∣c1268Num c1268High4 ∧
    c1268WeakStep∣c1268Num c1268Count31Phase3-c1268Num c1268High4 ∧
    ¬c1268G3∣c1268Num c1268Count31Phase3-c1268Num c1268High4:=by decide +kernel
#print axioms c1268_count31_distinct_phases
end Erdos287
