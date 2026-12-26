import AutomaticSharedGrids
import SharedGridCascade90
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- A two-row certificate with no hand-supplied grid constants.
Both rows separately permit 48 or leave the gap condition
feasible; the sequential certificate does not. -/
theorem cascade90_auto_first :
    autoGridPrune cascade90Pool cascade90First=cascade90Reduced:=by decide +kernel

theorem cascade90_auto_second_before :
    autoGridPrune cascade90Pool cascade90Second=cascade90Pool:=by decide +kernel

theorem cascade90_auto_second_after :
    autoGridPrune cascade90Reduced cascade90Second=cascade90Reduced.erase 48:=by decide +kernel

theorem cascade90_auto_bad_pair :
    48∉autoGridSweep cascade90Pool [cascade90First,cascade90Second] ∧
    49∉autoGridSweep cascade90Pool [cascade90First,cascade90Second] := by
  change 48∉autoGridPrune (autoGridPrune cascade90Pool cascade90First) cascade90Second ∧
    49∉autoGridPrune (autoGridPrune cascade90Pool cascade90First) cascade90Second
  rw [cascade90_auto_first,cascade90_auto_second_after]
  decide +kernel

theorem cascade90_automatic_exclusion (S:Finset ℕ)
    (hS:S⊆cascade90Pool) (hs:∑ n∈S,(1:ℚ)/n=1) (hg:gapSafe S 35 90):False :=
  auto_grid_sweep_gap_exclusion S cascade90Pool [cascade90First,cascade90Second] 35 90
    hS (by decide +kernel) hs hg 48 (by decide) (by decide) cascade90_auto_bad_pair
#print axioms cascade90_auto_second_after
#print axioms cascade90_automatic_exclusion
end Erdos287
