import ActualSharedGridNumerator
import HighGridExactBridge
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

def row28cofactors:Finset ℕ:={1,2,3,4}
def allowed28Complement:Finset ℕ:=(Finset.Icc 3 28).filter (fun n=>n%7≠0 ∧ n%4≠0)

/-- The ordinary prime test admits two nonempty patterns including
the endpoint 28; imposing the complementary grid removes both. -/
theorem row28_ordinary_pass :
    (∑ j∈({1,2,4}:Finset ℕ),12/j)%7=0 ∧
    (∑ j∈({3,4}:Finset ℕ),12/j)%7=0 := by decide +kernel

theorem row28_shared_grid_no_nonempty (J:Finset ℕ)
    (hJ:J⊆row28cofactors) (hpass:14∣∑ j∈J,12/j) : J=∅ := by
  have h:∀ J∈row28cofactors.powerset,14∣∑ j∈J,12/j→J=∅:=by decide +kernel
  exact h J (Finset.mem_powerset.mpr hJ) hpass

theorem row28_complement_grid :
    ∀ n∈allowed28Complement,0<n ∧ n∣1434168450 := by decide +kernel

theorem branch28_shared_grid_exclusion (J T:Finset ℕ)
    (hJ:J⊆row28cofactors) (h4:4∈J)
    (hT:T⊆allowed28Complement)
    (hs:(∑ j∈J,(1:ℚ)/(7*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1) : False := by
  have hJ':∀ j∈J,0<j ∧ j∣12:=by
    have h:∀ j∈row28cofactors,0<j ∧ j∣12:=by decide +kernel
    exact fun j hj=>h j (hJ hj)
  have h:=actual_shared_grid_numerator J T 7 12 1434168450 (by decide) (by decide) (by decide)
    (by decide) (by decide) hJ' (fun n hn=>row28_complement_grid n (hT hn)) hs
  have hmod:7*(12/Nat.gcd 12 1434168450)=14:=by decide
  rw [hmod] at h
  rw [row28_shared_grid_no_nonempty J hJ h] at h4
  simp at h4
#print axioms row28_ordinary_pass
#print axioms branch28_shared_grid_exclusion
end Erdos287
