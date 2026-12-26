import TerminalIntervalEntropy
import ExceptionalContactCount
open scoped BigOperators
namespace Erdos287

/-- Uniform common-pool entropy and a contact count combine
without assuming independence between the two prime labels.
This is a finite sufficient criterion for a contradiction. -/
theorem terminal_pool_contact_count (J P C:Finset ℕ) (D L B K:ℕ)
    (l r:ℕ→ℕ) (hD:0<D) (hJ:∀ c∈J,0<c ∧ c∣D)
    (hP:∀ p∈P,p.Prime ∧ L≤p)
    (hsize:∑ c∈J,D/c<L^(B+1))
    (hl:∀ p∈P,(C.filter (fun i=>l i=p)).card≤K)
    (hr:∀ p∈P,(C.filter (fun i=>r i=p)).card≤K)
    (hlarge:2*K*((subsetValues J (fun c=>(1:ℚ)/c)).card-1)*B<C.card) :
    ∃ i∈C,l i∉possibleBadPrimes P (numeratorValues J D) ∧ r i∉possibleBadPrimes P (numeratorValues J D) := by
  classical
  let E:=possibleBadPrimes P (numeratorValues J D)
  have hE:E⊆P:=Finset.filter_subset _ _
  have hcard:=common_pool_exception_budget J P D L B hD hJ hP hsize
  apply exceptional_contact_count C E l r K (fun p hp=>hl p (hE hp)) (fun p hp=>hr p (hE hp))
  have hh:=Nat.mul_le_mul_left (2*K) hcard
  nlinarith
#print axioms terminal_pool_contact_count
end Erdos287
