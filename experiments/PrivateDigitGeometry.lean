import PrivateDigitFixture
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Realize the mask choices as actual denominator sites (all sites
outside the two row carriers are retained). -/
def digitSites (p start n mask:ℕ):Finset ℕ:=
  ((Finset.range n).filter (fun i=>mask.testBit i)).image (fun i=>p*(start+i))
def digitBase:Finset ℕ:=Finset.Icc 20 100\
  (digitSites 11 2 8 255∪digitSites 13 2 6 63)
def digitCandidate (m:Fin 256) (n:Fin 64):Finset ℕ:=
  digitBase∪digitSites 11 2 8 m.val∪digitSites 13 2 6 n.val
/-- The local quotient numerator really is the cleared reciprocal mass
of selected physical row carriers. -/
theorem digit11_mass_transfer (m:Fin 256) (hm:11∣digit11 m):
    ((digit11Clear m:ℕ):ℚ)/2520=∑ d∈digitSites 11 2 8 m.val,(1:ℚ)/d := by
  -- finite certificates over individual menus, not joint masks
  have h:∀ m:Fin 256,11∣digit11 m→
    ((digit11Clear m:ℕ):ℚ)/2520=∑ d∈digitSites 11 2 8 m.val,(1:ℚ)/d := by decide +kernel
  exact h m hm
theorem digit13_mass_transfer (n:Fin 64) (hn:13∣digit13 n):
    ((digit13Clear n:ℕ):ℚ)/2520=∑ d∈digitSites 13 2 6 n.val,(1:ℚ)/d := by
  have h:∀ n:Fin 64,13∣digit13 n→
    ((digit13Clear n:ℕ):ℚ)/2520=∑ d∈digitSites 13 2 6 n.val,(1:ℚ)/d := by decide +kernel
  exact h n hn
theorem digit_gap_witnesses:
    gapSafe (digitCandidate 0 25) 20 100 ∧
    gapSafe (digitCandidate 21 48) 20 100 ∧
    26∉digitCandidate 21 48 := by
  have h0:∀ i:Fin 100,20 ≤ i.val→i.val ∈ digitCandidate 0 25∨i.val+1 ∈ digitCandidate 0 25:=by decide +kernel
  have h1:∀ i:Fin 100,20 ≤ i.val→i.val ∈ digitCandidate 21 48∨i.val+1 ∈ digitCandidate 21 48:=by decide +kernel
  exact ⟨⟨by decide +kernel,by decide +kernel,fun i hi hj=>h0 ⟨i,hj⟩ hi⟩,
    ⟨by decide +kernel,by decide +kernel,fun i hi hj=>h1 ⟨i,hj⟩ hi⟩,by decide +kernel⟩
#print axioms digit11_mass_transfer
#print axioms digit13_mass_transfer
#print axioms digit_gap_witnesses
end Erdos287

