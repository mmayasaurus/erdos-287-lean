import PeerHighWindow19
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh20P : Nat := 3829897
def peerHigh20H : Nat := peerHigh20P^778
def peerHigh20N : Nat := 6*peerHigh20H
def peerHigh20Q : Nat := peerHigh20N-1
def peerHigh20U : Nat := 13590*(peerHigh20Q/5000)
private theorem peerHigh20BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh20BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh20BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh20BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh20BasePrime149 : Nat.Prime 149 := by norm_num
private theorem peerHigh20BasePrime3829897 : Nat.Prime 3829897 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,3),(7,1),(17,1),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh20BasePrime2 | exact peerHigh20BasePrime3 | exact peerHigh20BasePrime7 | exact peerHigh20BasePrime17 | exact peerHigh20BasePrime149
  · decide +kernel
theorem peerHigh20PrimeP : peerHigh20P.Prime := peerHigh20BasePrime3829897
theorem peerHigh20PrimeQ : peerHigh20Q.Prime :=
  companion_pair_pocklington peerHigh20P 778 peerHigh20Q peerHigh20N 3 17018 peerHigh20PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh20Window : intervalExcluded (peerHigh20Q+1) peerHigh20U :=
  prime_power_adjacent_window_both peerHigh20Q 0 peerHigh20P 777 peerHigh20Q peerHigh20U 2 16
    peerHigh20PrimeQ peerHigh20PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh20Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh20U :=
  intervalExcluded_join _ peerHigh19U _ _ peerHigh19Interval peerHigh20Window (by decide +kernel)
theorem peerHigh20Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh20U :=
  intervalExcluded_join _ peerHigh19U _ _ (peerHigh19Joined h) peerHigh20Window (by decide +kernel)
#print axioms peerHigh20PrimeQ
#print axioms peerHigh20Window
#print axioms peerHigh20Interval
#print axioms peerHigh20Joined
end Erdos287
