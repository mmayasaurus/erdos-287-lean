import GeneralSharedGridPrune
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def cascade90Pool:Finset ℕ:={35,36,38,40,42,43,44,46,47,48,50,52,54,55,57,58,59,60,62,63,64,65,67,68,69,70,71,73,75,76,77,79,81,83,85,86,88,89,90}
def cascade90First:Finset ℕ:={64}
def cascade90Second:Finset ℕ:=cascade90Pool.filter (fun n=>6∣n)
def cascade90Reduced:Finset ℕ:=cascade90Pool.erase 64
def cascade90C:ℕ:=15120
def cascade90DBefore:ℕ:=20936238455604556612685944987200
def cascade90DAfter:ℕ:=2617029806950569576585743123400
def cascade90Old:Finset ℕ:=arbitraryGridPrune cascade90Pool cascade90Second cascade90C cascade90DBefore
def cascade90New:Finset ℕ:=arbitraryGridPrune cascade90Reduced cascade90Second cascade90C cascade90DAfter

theorem cascade90_old_modulus : cascade90C/Nat.gcd cascade90C cascade90DBefore=1:=by decide +kernel
theorem cascade90_new_modulus : cascade90C/Nat.gcd cascade90C cascade90DAfter=2:=by decide +kernel
theorem cascade90_first_prune :
    arbitraryGridPrune cascade90Pool cascade90First 64 5234059613901139153171486246800=cascade90Reduced:=by decide +kernel
theorem cascade90_old_survives : 48∈cascade90Old:=by decide +kernel
theorem cascade90_new_excludes : 48∉cascade90New:=by decide +kernel
theorem cascade90_old_gap : gapSafe cascade90Reduced 35 90 ∧ gapSafe cascade90Old 35 90 := by
  constructor <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩
  · have h:∀ i∈Finset.Ico 35 90,i∈cascade90Reduced∨i+1∈cascade90Reduced:=by decide +kernel
    intro i hi hj;exact h i (Finset.mem_Ico.mpr ⟨hi,hj⟩)
  · have h:∀ i∈Finset.Ico 35 90,i∈cascade90Old∨i+1∈cascade90Old:=by decide +kernel
    intro i hi hj;exact h i (Finset.mem_Ico.mpr ⟨hi,hj⟩)

/-- A genuine cascading restriction: removing a row's impossible
site doubles the modulus of another row and removes a previously
permitted site, causing a forbidden adjacent omission. -/
theorem cascade90_exact_exclusion (S:Finset ℕ) (hS:S⊆cascade90Pool) (hg:gapSafe S 35 90)
    (hs:∑ n∈S,(1:ℚ)/n=1) : False := by
  have hI:∀ n∈cascade90Pool,0<n ∧ (if n∈cascade90First then n∣64 else n∣5234059613901139153171486246800):=by decide +kernel
  have h1:=arbitrary_grid_prune_safe S cascade90Pool cascade90First 64 5234059613901139153171486246800 hS (by decide) (by decide) hI hs
  rw [cascade90_first_prune] at h1
  have hI2:∀ n∈cascade90Reduced,0<n ∧ (if n∈cascade90Second then n∣cascade90C else n∣cascade90DAfter):=by decide +kernel
  have h2:=arbitrary_grid_prune_safe S cascade90Reduced cascade90Second cascade90C cascade90DAfter h1 (by decide) (by decide) hI2 hs
  have h2':S⊆cascade90New:=h2
  have hna:48∉cascade90New:=by decide +kernel
  have hnb:49∉cascade90New:=by decide +kernel
  exact (hg.2.2 48 (by decide) (by decide)).elim (fun h=>hna (h2' h)) (fun h=>hnb (h2' h))
#print axioms cascade90_old_gap
#print axioms cascade90_exact_exclusion
end Erdos287
