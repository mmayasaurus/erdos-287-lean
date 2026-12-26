import AutomaticGridMonotone
open scoped BigOperators
namespace Erdos287

/-- One full sweep is descending and monotone on positive pools. -/
theorem auto_grid_sweep_monotone (I J:Finset ℕ) (rows:List (Finset ℕ))
    (hIJ:I⊆J) (hJ:∀ n∈J,0<n) :
    autoGridSweep I rows⊆autoGridSweep J rows := by
  induction rows generalizing I J with
  | nil=>exact hIJ
  | cons R rows ih=>
    exact ih (autoGridPrune I R) (autoGridPrune J R) (auto_grid_prune_monotone I J R hIJ hJ)
      (fun n hn=>hJ n (auto_grid_prune_subset J R hn))

def autoGridRounds (rows:List (Finset ℕ)) (k:ℕ) (I:Finset ℕ):Finset ℕ :=
  Nat.rec I (fun _ S=>autoGridSweep S rows) k

theorem auto_grid_rounds_subset (rows:List (Finset ℕ)) (k:ℕ) (I:Finset ℕ) :
    autoGridRounds rows k I⊆I := by
  induction k with
  | zero=>exact Finset.Subset.refl _
  | succ k ih=>exact (auto_grid_sweep_subset (autoGridRounds rows k I) rows).trans ih

theorem auto_grid_rounds_safe (rows:List (Finset ℕ)) (k:ℕ) (S I:Finset ℕ)
    (hS:S⊆I) (hI:∀ n∈I,0<n) (hs:∑ n∈S,(1:ℚ)/n=1) :
    S⊆autoGridRounds rows k I := by
  induction k with
  | zero=>exact hS
  | succ k ih =>
    exact auto_grid_sweep_safe S (autoGridRounds rows k I) rows ih
      (fun n hn=>hI n (auto_grid_rounds_subset rows k I hn)) hs

theorem auto_grid_rounds_succ_subset (rows:List (Finset ℕ)) (k:ℕ) (I:Finset ℕ) :
    autoGridRounds rows (k+1) I⊆autoGridRounds rows k I :=
  auto_grid_sweep_subset (autoGridRounds rows k I) rows

theorem auto_grid_rounds_stable (rows:List (Finset ℕ)) (I:Finset ℕ) (j k:ℕ)
    (hj:autoGridRounds rows (j+1) I=autoGridRounds rows j I) :
    autoGridRounds rows (j+k) I=autoGridRounds rows j I := by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [show j+(k+1)=j+k+1 by omega]
    change autoGridSweep (autoGridRounds rows (j+k) I) rows=_
    rw [ih]
    exact hj

/-- At most |I| rounds suffice for a fixed point. -/
theorem auto_grid_rounds_fixed (rows:List (Finset ℕ)) (I:Finset ℕ) :
    autoGridRounds rows (I.card+1) I=autoGridRounds rows I.card I := by
  classical
  by_contra h
  have hstrict:∀ j≤I.card,
      (autoGridRounds rows (j+1) I).card<(autoGridRounds rows j I).card:=by
    intro j hj
    have hne:autoGridRounds rows (j+1) I≠autoGridRounds rows j I:=by
      intro he
      have h1:=auto_grid_rounds_stable rows I j (I.card-j) he
      have h2:=auto_grid_rounds_stable rows I j (I.card+1-j) he
      rw [show j+(I.card-j)=I.card by omega] at h1
      rw [show j+(I.card+1-j)=I.card+1 by omega] at h2
      exact h (h2.trans h1.symm)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨auto_grid_rounds_succ_subset rows j I,hne⟩)
  have hh:∀ j≤I.card+1,(autoGridRounds rows j I).card+j≤I.card:=by
    intro j
    induction j with
    | zero=>intro _;simp [autoGridRounds]
    | succ j ih=>
      intro hj
      have hh:=ih (by omega)
      have ht:=hstrict j (by omega)
      omega
  have hbad:=hh (I.card+1) le_rfl
  omega
#print axioms auto_grid_sweep_monotone
#print axioms auto_grid_rounds_safe
#print axioms auto_grid_rounds_fixed
end Erdos287
