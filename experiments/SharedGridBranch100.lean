import SharedGridBranchTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

def branch100Allowed:Finset ℕ:=(Finset.Icc 27 100).filter (fun n=>13∣n ∨ ¬7∣n)
def branch100Row:Finset ℕ:={39,52,65,78,91}
def branch100Pass:Finset ℕ:={78,91}

theorem row100_pass : (∑ n∈branch100Pass,420/(n/13))%13=0 := by decide +kernel
theorem row100_unique_nonempty_pass (R:Finset ℕ)
    (hR:R⊆branch100Row) (hpass:13∣∑ n∈R,420/(n/13)) :
    R=∅ ∨ R=branch100Pass := by
  have h:∀ R∈branch100Row.powerset,13∣∑ n∈R,420/(n/13)→R=∅∨R=branch100Pass:=by decide +kernel
  exact h R (Finset.mem_powerset.mpr hR) hpass

/-- In this branch the 13-row must be empty, not merely pass
its ordinary prime congruence. No assumption about geometric
choices in the complement is required. -/
theorem branch100_row_empty (S:Finset ℕ)
    (hS:S⊆branch100Allowed) (hs:∑ n∈S,(1:ℚ)/n=1) :
    S.filter (fun n=>13∣n)=∅ := by
  let D:=109451138508182852691575838203002046400
  have hI:∀ n∈branch100Allowed,0<n ∧ (if 13∣n then n/13∣420 else n∣D):=by decide +kernel
  have h:=actual_selection_shared_grid S branch100Allowed 13 420 D hS (by decide) (by decide) (by decide) (by decide) (by decide) hI hs
  have hmod:13*(420/Nat.gcd 420 D)=91:=by decide +kernel
  rw [hmod] at h
  let R:=S.filter (fun n=>13∣n)
  have hR:R⊆branch100Row:=by
    intro n hn
    have hh:∀ n∈branch100Allowed.filter (fun n=>13∣n),n∈branch100Row:=by decide +kernel
    exact hh n (Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩)
  have hh:∀ R∈branch100Row.powerset,91∣∑ n∈R,420/(n/13)→R=∅:=by decide +kernel
  exact hh R (Finset.mem_powerset.mpr hR) h
#print axioms row100_unique_nonempty_pass
#print axioms branch100_row_empty
end Erdos287
