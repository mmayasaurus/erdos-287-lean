import SharedGridBranchTransfer
open scoped BigOperators
namespace Erdos287

/-- A finite candidate pool can be pruned using the strengthened
row modulus. If a cofactor site occurs in no passing subset, it
cannot be selected in any exact solution supported in the pool. -/
def sharedGridMenu (I:Finset ℕ) (p C D:ℕ):Finset (Finset ℕ) :=
  (I.filter (fun n=>p∣n)).powerset.filter
    (fun R=>p*(C/Nat.gcd C D)∣∑ n∈R,C/(n/p))

theorem shared_grid_menu_contains_actual (S I:Finset ℕ) (p C D:ℕ)
    (hS:S⊆I) (hp:p.Prime) (hC:0<C) (hD:0<D) (hpC:¬p∣C) (hpD:¬p∣D)
    (hI:∀ n∈I,0<n ∧ (if p∣n then n/p∣C else n∣D))
    (hs:∑ n∈S,(1:ℚ)/n=1) :
    S.filter (fun n=>p∣n)∈sharedGridMenu I p C D := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset_filter _ hS),?_⟩
  exact actual_selection_shared_grid S I p C D hS hp hC hD hpC hpD hI hs

def sharedGridPrune (I:Finset ℕ) (p C D:ℕ):Finset ℕ :=
  I.filter (fun n=>¬p∣n) ∪ (sharedGridMenu I p C D).biUnion id

theorem shared_grid_prune_safe (S I:Finset ℕ) (p C D:ℕ)
    (hS:S⊆I) (hp:p.Prime) (hC:0<C) (hD:0<D) (hpC:¬p∣C) (hpD:¬p∣D)
    (hI:∀ n∈I,0<n ∧ (if p∣n then n/p∣C else n∣D))
    (hs:∑ n∈S,(1:ℚ)/n=1) :
    S⊆sharedGridPrune I p C D := by
  classical
  intro n hn
  by_cases hnp:p∣n
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨S.filter (fun n=>p∣n),shared_grid_menu_contains_actual S I p C D hS hp hC hD hpC hpD hI hs,
        Finset.mem_filter.mpr ⟨hn,hnp⟩⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS hn,hnp⟩)

theorem shared_grid_prune_subset (I:Finset ℕ) (p C D:ℕ) :
    sharedGridPrune I p C D⊆I := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_filter.mp h).1
  · obtain ⟨R,hR,hnR⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1) hnR)).1

/-- Iterating valid pruning steps preserves every actual exact
solution. The grids may be recomputed after each pruning step. -/
theorem shared_grid_iterated_safe (I:ℕ→Finset ℕ) (p C D:ℕ→ℕ) (k:ℕ)
    (S:Finset ℕ) (hS:S⊆I 0) (hs:∑ n∈S,(1:ℚ)/n=1)
    (hstep:∀ i<k,I (i+1)=sharedGridPrune (I i) (p i) (C i) (D i))
    (hdata:∀ i<k,(p i).Prime ∧ 0<C i ∧ 0<D i ∧ ¬p i∣C i ∧ ¬p i∣D i ∧
      ∀ n∈I i,0<n ∧ (if p i∣n then n/p i∣C i else n∣D i)) :
    S⊆I k := by
  have h:∀ j≤k,S⊆I j:=by
    intro j
    induction j with
    | zero=>intro _;exact hS
    | succ j ih=>
      intro hj
      have hlt:j<k:=by omega
      obtain ⟨hp,hC,hD,hpC,hpD,hI⟩:=hdata j hlt
      rw [hstep j hlt]
      exact shared_grid_prune_safe S (I j) (p j) (C j) (D j) (ih (by omega)) hp hC hD hpC hpD hI hs
  exact h k le_rfl
#print axioms shared_grid_menu_contains_actual
#print axioms shared_grid_prune_safe
#print axioms shared_grid_prune_subset
#print axioms shared_grid_iterated_safe
end Erdos287
