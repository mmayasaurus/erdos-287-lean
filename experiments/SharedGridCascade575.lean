import SharedGridBranch575
import SharedGridRowPrune
open scoped BigOperators
namespace Erdos287

/-- The stronger menu pruning empties the 41-row in the branch.
The original branch has a gap-safe ordinary-pass witness, but
after this exact pruning at least one adjacent pair is missing. -/
theorem branch575_pruned_pool :
    sharedGridPrune branch575Allowed 41 360360 branch575D =
      branch575Allowed.filter (fun n=>¬41∣n) := by decide +kernel

theorem branch575_gap_exclusion (S:Finset ℕ)
    (hS:S⊆branch575Allowed) (hg:gapSafe S 286 575)
    (hs:∑ n∈S,(1:ℚ)/n=1) : False := by
  have hI:∀ n∈branch575Allowed,0<n ∧ (if 41∣n then n/41∣360360 else n∣branch575D):=by decide +kernel
  have h:=shared_grid_prune_safe S branch575Allowed 41 360360 branch575D hS (by decide) (by decide) (by decide) (by decide) (by decide) hI hs
  rw [branch575_pruned_pool] at h
  have hpair:∃ n∈Finset.Ico 286 575,n∉branch575Allowed.filter (fun n=>¬41∣n) ∧
      n+1∉branch575Allowed.filter (fun n=>¬41∣n):=by decide +kernel
  obtain ⟨n,hn',h1,h2⟩:=hpair
  obtain ⟨hl,hu⟩:=Finset.mem_Ico.mp hn'
  exact (hg.2.2 n hl hu).elim (fun hn=>h1 (h hn)) (fun hn=>h2 (h hn))
#print axioms branch575_pruned_pool
#print axioms branch575_gap_exclusion
end Erdos287
