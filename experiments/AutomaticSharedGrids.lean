import GeneralSharedGridPrune
open scoped BigOperators
namespace Erdos287

/-- The canonical row grid is the LCM of the currently allowed
denominators. Both grids can be recomputed after each pruning. -/
def autoRowGrid (I R:Finset ℕ):ℕ := (I∩R).lcm id
def autoComplementGrid (I R:Finset ℕ):ℕ := (I\R).lcm id
def autoGridPrune (I R:Finset ℕ):Finset ℕ :=
  arbitraryGridPrune I R (autoRowGrid I R) (autoComplementGrid I R)

theorem auto_grid_prune_safe (S I R:Finset ℕ)
    (hS:S⊆I) (hI:∀ n∈I,0<n) (hs:∑ n∈S,(1:ℚ)/n=1) :
    S⊆autoGridPrune I R := by
  classical
  have hC:0<autoRowGrid I R:=by
    apply Nat.pos_of_ne_zero
    unfold autoRowGrid
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hI n (Finset.mem_inter.mp hn).1).ne'
  have hD:0<autoComplementGrid I R:=by
    apply Nat.pos_of_ne_zero
    unfold autoComplementGrid
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hI n (Finset.mem_sdiff.mp hn).1).ne'
  apply arbitrary_grid_prune_safe S I R _ _ hS hC hD _ hs
  intro n hn
  refine ⟨hI n hn,?_⟩
  by_cases hr:n∈R
  · rw [if_pos hr]
    exact Finset.dvd_lcm (Finset.mem_inter.mpr ⟨hn,hr⟩)
  · rw [if_neg hr]
    exact Finset.dvd_lcm (Finset.mem_sdiff.mpr ⟨hn,hr⟩)

theorem auto_grid_prune_subset (I R:Finset ℕ) : autoGridPrune I R⊆I := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_sdiff.mp h).1
  · obtain ⟨A,hA,hnA⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) hnA)).1

def autoGridSweep (I:Finset ℕ) (rows:List (Finset ℕ)):Finset ℕ :=
  rows.foldl autoGridPrune I

theorem auto_grid_sweep_subset (I:Finset ℕ) (rows:List (Finset ℕ)) :
    autoGridSweep I rows⊆I := by
  induction rows generalizing I with
  | nil=>exact Finset.Subset.refl _
  | cons R rows ih =>
    exact (ih (autoGridPrune I R)).trans (auto_grid_prune_subset I R)

theorem auto_grid_sweep_safe (S I:Finset ℕ) (rows:List (Finset ℕ))
    (hS:S⊆I) (hI:∀ n∈I,0<n) (hs:∑ n∈S,(1:ℚ)/n=1) :
    S⊆autoGridSweep I rows := by
  induction rows generalizing I with
  | nil=>exact hS
  | cons R rows ih =>
    exact ih (autoGridPrune I R) (auto_grid_prune_safe S I R hS hI hs)
      (fun n hn=>hI n (auto_grid_prune_subset I R hn))

/-- A contradiction certificate requires just an ordered list of
row pools, not precomputed grid data or chosen moduli. -/
theorem auto_grid_sweep_gap_exclusion (S I:Finset ℕ) (rows:List (Finset ℕ)) (a M:ℕ)
    (hS:S⊆I) (hI:∀ n∈I,0<n) (hs:∑ n∈S,(1:ℚ)/n=1) (hg:gapSafe S a M)
    (i : ℕ) (hi : a ≤ i) (hm : i < M)
    (hbad:i∉autoGridSweep I rows ∧ i+1∉autoGridSweep I rows) : False := by
  have h:=auto_grid_sweep_safe S I rows hS hI hs
  exact (hg.2.2 i hi hm).elim (fun hn=>hbad.1 (h hn)) (fun hn=>hbad.2 (h hn))
#print axioms auto_grid_prune_safe
#print axioms auto_grid_sweep_safe
#print axioms auto_grid_sweep_gap_exclusion
end Erdos287
