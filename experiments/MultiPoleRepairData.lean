import LargePoleGridStrength
import ThresholdLCMDivisor
import LargePoleGridBracketFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def mrBad : Finset ℕ := {557,563,569,587,613,643,647,677,709,739,751,773,787}
def mrRestore : Finset ℕ := {562,564,570,586,588,612,614,642,644,646,678,708,710,738,740,750,752,774,786,788}
def mrOmit : Finset ℕ := {1376,1378,1384,1392,1394,1402,1406,1414,1444,1466,1514,1556,1592,1594}
def mrA : Finset ℕ := (lpA \ (mrBad∪mrOmit))∪mrRestore
def mrBase : Finset ℕ := mrA \ (lpPairs.toFinset.biUnion lpU)
def mrMass : ℚ := ∑ d∈mrBase,(1:ℚ)/d
theorem mr_sub : mrA⊆Finset.Icc 350 1600 := by
  apply Finset.union_subset
  · exact Finset.sdiff_subset.trans lp_sub
  · decide +kernel
theorem mr_rest_small : ∀ d∈mrRestore,0<d∧d≤800 := by decide +kernel
theorem mr_smooth : ∀ d∈mrA,boundedPrimePowers d 800 := by
  intro d hd
  rcases Finset.mem_union.mp hd with hh|hh
  · exact lp_all_sites_smooth d (Finset.mem_sdiff.mp hh).1
  · exact small_factor_power_bound d 800 (mr_rest_small d hh).1 (mr_rest_small d hh).2
theorem mr_high : Nat.lcmUpto 1600/Nat.lcmUpto 800∣∑ d∈mrA,Nat.lcmUpto 1600/d := by
  apply Finset.dvd_sum
  intro d hd
  have h:=Finset.mem_Icc.mp (mr_sub hd)
  exact threshold_lcm_preserved 1600 800 d (by decide) ⟨by omega,h.2⟩ (mr_smooth d hd)

#print axioms mr_high
end Erdos287
