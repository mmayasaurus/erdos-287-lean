import CompensationAdjacency
open scoped BigOperators
/-! A weighted packing certificate for adjacent retained edges.
Each row requires a lower bound on selected edges in its region.
The weights may overlap, but the sum at each edge is at most one. -/
theorem weighted_compensation_edges {R E : Type*} [DecidableEq R] [DecidableEq E]
    (rows : Finset R) (edges : Finset E) (region : R → Finset E)
    (demand : R → ℕ) (weight : R → ℚ)
    (hs : ∀ r ∈ rows, region r ⊆ edges)
    (hw : ∀ r ∈ rows, 0 ≤ weight r)
    (hd : ∀ r ∈ rows, demand r ≤ (region r).card)
    (hc : ∀ e ∈ edges, (∑ r ∈ rows, if e ∈ region r then weight r else 0) ≤ 1) :
    (∑ r ∈ rows, weight r * (demand r : ℚ)) ≤ (edges.card : ℚ) := by
  calc
    _ ≤ ∑ r ∈ rows, weight r * ((region r).card : ℚ) :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (by exact_mod_cast hd r hr) (hw r hr)
    _ = ∑ r ∈ rows, ∑ e ∈ edges, if e ∈ region r then weight r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_filter]
      have he : edges.filter (fun e => e ∈ region r) = region r := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h=>⟨hs r hr h,h⟩⟩
      rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ e ∈ edges, ∑ r ∈ rows, if e ∈ region r then weight r else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ edges, (1:ℚ) := Finset.sum_le_sum hc
    _ = _ := by simp
#print axioms weighted_compensation_edges

theorem row_surplus_demand (L : List Bool) :
    2 * ones L - (L.length+1) ≤ adjacentOnes L := by
  have h := adjacent_occupancy L
  omega
#print axioms row_surplus_demand
