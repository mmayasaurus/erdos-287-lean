import ParityPrimeAnchors
open scoped BigOperators
/-- Deterministic exception count: if each failed progression loses
at least delta of its expected count, an aggregate discrepancy
bound limits how many parity-anchor rows can fail.
This is the finite input for applying Bombieri–Vinogradov. -/
theorem parity_anchor_exception_bound {R : Type*} [DecidableEq R]
    (rows : Finset R) (x y u v : R→ℚ) (delta E : ℚ)
    (hd : 0<delta)
    (hE : ∑ r∈rows,(|x r-u r|+|y r-v r|)≤E)
    (hbad : ∀ r∈rows,x r<u r/2 ∨ y r<v r/2 →
      delta≤|x r-u r|+|y r-v r|) :
    (((rows.filter (fun r=>x r<u r/2 ∨ y r<v r/2)).card:ℕ):ℚ)*delta≤E := by
  classical
  let S := rows.filter (fun r=>x r<u r/2 ∨ y r<v r/2)
  have hsub : S⊆rows := Finset.filter_subset _ _
  calc
    _ = ∑ r∈S,delta := by simp [S,nsmul_eq_mul]
    _ ≤ ∑ r∈S,(|x r-u r|+|y r-v r|) := Finset.sum_le_sum (fun r hr=>
      hbad r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    _ ≤ ∑ r∈rows,(|x r-u r|+|y r-v r|) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr hn=>by positivity)
    _ ≤ E := hE
#print axioms parity_anchor_exception_bound
