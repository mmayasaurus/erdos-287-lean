import ContactDebtPartition171
open scoped BigOperators
namespace Erdos287

/-- The dual certificate actually excludes an entire interval of
row subtotals, rather than only a single preassigned rational mass. -/
theorem debt171_mass_lower (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1):
    (53:ℚ)/765≤∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n)) := by
  let A:=debt171ActualRow S
  have hc:=debt171_count_cover S hS hg
  let T:=∑ p∈debt171Rows,debt171Mass p (A p)
  have h:=contact_mass_dual_bound debt171Rows (fun p=>debt171Count p (A p))
    (fun p=>debt171Mass p (A p)) debt171Alpha 85 6 T hc rfl
    (fun p hp=>debt171_local p hp _ (debt171_actual_menu S p hp hS hs))
  have hα:(∑ p∈debt171Rows,debt171Alpha p)=1/9:=by decide +kernel
  rw [hα] at h
  have hT:T=(∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n))):=by
    unfold T
    apply Finset.sum_congr rfl
    intro p hp
    exact debt171_actual_row_mass S p hp hS
  rw [←hT]
  linarith

theorem debt171_core_upper (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1):
    gridMass (debt171Core S)≤712/765 := by
  have h:=debt171_mass_lower S hS hg hs
  have hsum:=(debt171_partition_mass S hS).trans hs
  linarith
#print axioms debt171_mass_lower
#print axioms debt171_core_upper
end Erdos287
