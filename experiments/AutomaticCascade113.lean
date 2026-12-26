import AutomaticGridGreatestFixed
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def cascade113Pool:Finset ℕ:=(Finset.Icc 43 113).filter (fun n=>n%2=1 ∨ 13∣n)
def cascade113R:Finset ℕ:=cascade113Pool.filter (fun n=>4∣n)
def cascade113T:Finset ℕ:=cascade113Pool.filter (fun n=>3∣n)
def cascade113After:Finset ℕ:=cascade113Pool\{52,104}
def cascade113Before:Finset ℕ:=autoGridPrune cascade113Pool cascade113T
def cascade113End:Finset ℕ:=autoGridPrune cascade113After cascade113T

theorem cascade113_first : autoGridPrune cascade113Pool cascade113R=cascade113After:=by decide +kernel
theorem cascade113_before_mod : autoRowGrid cascade113Pool cascade113T/Nat.gcd (autoRowGrid cascade113Pool cascade113T) (autoComplementGrid cascade113Pool cascade113T)=309844845:=by decide +kernel
theorem cascade113_after_mod : autoRowGrid cascade113After cascade113T/Nat.gcd (autoRowGrid cascade113After cascade113T) (autoComplementGrid cascade113After cascade113T)=619689690:=by decide +kernel
theorem cascade113_new_site : 78∈cascade113Before ∧ 78∉cascade113End:=by decide +kernel
theorem cascade113_auto_equiv : autoGridSweep cascade113Pool [cascade113R,cascade113T]=cascade113End:=by
  change autoGridPrune (autoGridPrune cascade113Pool cascade113R) cascade113T=_
  rw [cascade113_first];rfl

theorem cascade113_exact_exclusion (S:Finset ℕ)
    (hS:S⊆cascade113Pool) (hs:∑ n∈S,(1:ℚ)/n=1) (hg:gapSafe S 43 113):False := by
  have hbad:∃ n∈Finset.Ico 43 113,n∉cascade113End ∧ n+1∉cascade113End:=by decide +kernel
  obtain ⟨n,hn,ha,hb⟩:=hbad
  obtain ⟨hlo,hhi⟩:=Finset.mem_Ico.mp hn
  apply auto_grid_sweep_gap_exclusion S cascade113Pool [cascade113R,cascade113T] 43 113
    hS (by decide +kernel) hs hg n hlo hhi
  rw [cascade113_auto_equiv]
  exact ⟨ha,hb⟩
#print axioms cascade113_new_site
#print axioms cascade113_exact_exclusion
end Erdos287
