import PeerHighWindow38
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh39P : Nat := 1737298057263697177
def peerHigh39H : Nat := peerHigh39P^281
def peerHigh39N : Nat := 12*peerHigh39H
def peerHigh39Q : Nat := peerHigh39N-1
def peerHigh39U : Nat := 13590*(peerHigh39Q/5000)
private theorem peerHigh39BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh39BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh39BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh39BasePrime97 : Nat.Prime 97 := by norm_num
private theorem peerHigh39BasePrime4231 : Nat.Prime 4231 := by norm_num
private theorem peerHigh39BasePrime41 : Nat.Prime 41 := by norm_num
private theorem peerHigh39BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh39BasePrime123619 : Nat.Prime 123619 := by norm_num
private theorem peerHigh39BasePrime74171401 : Nat.Prime 74171401 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(5,2),(123619,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh39BasePrime2 | exact peerHigh39BasePrime3 | exact peerHigh39BasePrime5 | exact peerHigh39BasePrime123619
  · decide +kernel
private theorem peerHigh39BasePrime6082054883 : Nat.Prime 6082054883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(41,1),(74171401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh39BasePrime2 | exact peerHigh39BasePrime41 | exact peerHigh39BasePrime74171401
  · decide +kernel
private theorem peerHigh39BasePrime1737298057263697177 : Nat.Prime 1737298057263697177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,1),(29,1),(97,1),(4231,1),(6082054883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh39BasePrime2 | exact peerHigh39BasePrime3 | exact peerHigh39BasePrime29 | exact peerHigh39BasePrime97 | exact peerHigh39BasePrime4231 | exact peerHigh39BasePrime6082054883
  · decide +kernel
theorem peerHigh39PrimeP : peerHigh39P.Prime := peerHigh39BasePrime1737298057263697177
theorem peerHigh39PrimeQ : peerHigh39Q.Prime :=
  companion_pair_pocklington peerHigh39P 281 peerHigh39Q peerHigh39N 3 17031 peerHigh39PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh39Window : intervalExcluded (peerHigh39Q+1) peerHigh39U :=
  prime_power_adjacent_window_both peerHigh39Q 0 peerHigh39P 280 peerHigh39Q peerHigh39U 2 32
    peerHigh39PrimeQ peerHigh39PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh39Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh39U :=
  intervalExcluded_join _ peerHigh38U _ _ peerHigh38Interval peerHigh39Window (by decide +kernel)
theorem peerHigh39Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh39U :=
  intervalExcluded_join _ peerHigh38U _ _ (peerHigh38Joined h) peerHigh39Window (by decide +kernel)
#print axioms peerHigh39PrimeQ
#print axioms peerHigh39Window
#print axioms peerHigh39Interval
#print axioms peerHigh39Joined
end Erdos287
