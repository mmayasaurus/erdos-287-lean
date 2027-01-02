import PeerHighWindow13
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh14P : Nat := 1563914192171887
def peerHigh14H : Nat := peerHigh14P^337
def peerHigh14N : Nat := 2*peerHigh14H
def peerHigh14Q : Nat := peerHigh14N-1
def peerHigh14U : Nat := 13590*(peerHigh14Q/5000)
private theorem peerHigh14BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh14BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh14BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh14BasePrime16301 : Nat.Prime 16301 := by norm_num
private theorem peerHigh14BasePrime47 : Nat.Prime 47 := by norm_num
private theorem peerHigh14BasePrime89 : Nat.Prime 89 := by norm_num
private theorem peerHigh14BasePrime2441 : Nat.Prime 2441 := by norm_num
private theorem peerHigh14BasePrime20421407 : Nat.Prime 20421407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(47,1),(89,1),(2441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh14BasePrime2 | exact peerHigh14BasePrime47 | exact peerHigh14BasePrime89 | exact peerHigh14BasePrime2441
  · decide +kernel
private theorem peerHigh14BasePrime1563914192171887 : Nat.Prime 1563914192171887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(29,1),(16301,1),(20421407,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh14BasePrime2 | exact peerHigh14BasePrime3 | exact peerHigh14BasePrime29 | exact peerHigh14BasePrime16301 | exact peerHigh14BasePrime20421407
  · decide +kernel
theorem peerHigh14PrimeP : peerHigh14P.Prime := peerHigh14BasePrime1563914192171887
theorem peerHigh14PrimeQ : peerHigh14Q.Prime :=
  companion_pair_pocklington peerHigh14P 337 peerHigh14Q peerHigh14N 3 17012 peerHigh14PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh14Window : intervalExcluded (peerHigh14Q+1) peerHigh14U :=
  prime_power_adjacent_window_both peerHigh14Q 0 peerHigh14P 336 peerHigh14Q peerHigh14U 2 5
    peerHigh14PrimeQ peerHigh14PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh14Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh14U :=
  intervalExcluded_join _ peerHigh13U _ _ peerHigh13Interval peerHigh14Window (by decide +kernel)
theorem peerHigh14Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh14U :=
  intervalExcluded_join _ peerHigh13U _ _ (peerHigh13Joined h) peerHigh14Window (by decide +kernel)
#print axioms peerHigh14PrimeQ
#print axioms peerHigh14Window
#print axioms peerHigh14Interval
#print axioms peerHigh14Joined
end Erdos287
