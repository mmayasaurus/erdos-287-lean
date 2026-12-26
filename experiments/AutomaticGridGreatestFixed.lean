import AutomaticGridFixedPoint
open scoped BigOperators
namespace Erdos287

def autoGridCore (rows:List (Finset ℕ)) (I:Finset ℕ):Finset ℕ :=
  autoGridRounds rows I.card I

theorem auto_grid_core_fixed (rows:List (Finset ℕ)) (I:Finset ℕ) :
    autoGridSweep (autoGridCore rows I) rows=autoGridCore rows I :=
  auto_grid_rounds_fixed rows I

theorem auto_grid_core_safe (rows:List (Finset ℕ)) (I S:Finset ℕ)
    (hS:S⊆I) (hI:∀ n∈I,0<n) (hs:∑ n∈S,(1:ℚ)/n=1) : S⊆autoGridCore rows I :=
  auto_grid_rounds_safe rows I.card S I hS hI hs

/-- The computed core is the largest pool contained in I that
is fixed by the entire sweep. This enables search certificates
that stop when no further pruning is possible. -/
theorem auto_grid_core_greatest (rows:List (Finset ℕ)) (I J:Finset ℕ)
    (hJI:J⊆I) (hI:∀ n∈I,0<n) (hfix:autoGridSweep J rows=J) :
    J⊆autoGridCore rows I := by
  have h:∀ k,J⊆autoGridRounds rows k I:=by
    intro k
    induction k with
    | zero=>exact hJI
    | succ k ih=>
      have hh:=auto_grid_sweep_monotone J (autoGridRounds rows k I) rows ih
        (fun n hn=>hI n (auto_grid_rounds_subset rows k I hn))
      rw [hfix] at hh
      exact hh
  exact h I.card

/-- A sweep fixed point is fixed by every individual row rule,
because every rule can only delete sites. -/
theorem auto_grid_sweep_fixed_each (I:Finset ℕ) (rows:List (Finset ℕ))
    (hfix:autoGridSweep I rows=I) (R:Finset ℕ) (hR:R∈rows) :
    autoGridPrune I R=I := by
  induction rows generalizing I with
  | nil=>simp at hR
  | cons A rows ih =>
    have htail:autoGridSweep (autoGridPrune I A) rows=I:=hfix
    have hsub:=auto_grid_sweep_subset (autoGridPrune I A) rows
    rw [htail] at hsub
    have he:autoGridPrune I A=I:=Finset.Subset.antisymm (auto_grid_prune_subset I A) hsub
    rw [he] at htail
    rcases List.mem_cons.mp hR with h|h
    · subst R;exact he
    · exact ih I htail h

theorem auto_grid_core_fixed_each (I:Finset ℕ) (rows:List (Finset ℕ)) (R:Finset ℕ) (hR:R∈rows) :
    autoGridPrune (autoGridCore rows I) R=autoGridCore rows I :=
  auto_grid_sweep_fixed_each _ rows (auto_grid_core_fixed rows I) R hR

/-- The terminal result is independent of the row order, provided
each sweep uses the same set of rows (repetitions allowed). -/
theorem auto_grid_core_order_independent (I:Finset ℕ) (A B:List (Finset ℕ))
    (hI:∀ n∈I,0<n) (hAB:∀ R,R∈A↔R∈B) :
    autoGridCore A I=autoGridCore B I := by
  have hs (J:Finset ℕ) (L:List (Finset ℕ)) (h:∀ R∈L,autoGridPrune J R=J) :
      autoGridSweep J L=J := by
    induction L with
    | nil=>rfl
    | cons R rs ih =>
      change autoGridSweep (autoGridPrune J R) rs=J
      rw [h R (List.mem_cons_self ..)]
      exact ih (fun T hT=>h T (List.mem_cons_of_mem _ hT))
  apply Finset.Subset.antisymm
  · apply auto_grid_core_greatest B I (autoGridCore A I) (auto_grid_rounds_subset A I.card I) hI
    exact hs _ B (fun R hR=>auto_grid_core_fixed_each I A R ((hAB R).mpr hR))
  · apply auto_grid_core_greatest A I (autoGridCore B I) (auto_grid_rounds_subset B I.card I) hI
    exact hs _ A (fun R hR=>auto_grid_core_fixed_each I B R ((hAB R).mp hR))
#print axioms auto_grid_core_greatest
#print axioms auto_grid_core_fixed_each
#print axioms auto_grid_core_order_independent
end Erdos287
