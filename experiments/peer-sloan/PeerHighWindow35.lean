import PeerHighWindow34
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh35P : Nat := 124827401
def peerHigh35H : Nat := peerHigh35P^633
def peerHigh35N : Nat := 4*peerHigh35H
def peerHigh35Q : Nat := peerHigh35N-1
def peerHigh35U : Nat := 13590*(peerHigh35Q/5000)
private theorem peerHigh35BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh35BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh35BasePrime479 : Nat.Prime 479 := by norm_num
private theorem peerHigh35BasePrime1303 : Nat.Prime 1303 := by norm_num
private theorem peerHigh35BasePrime124827401 : Nat.Prime 124827401 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,2),(479,1),(1303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh35BasePrime2 | exact peerHigh35BasePrime5 | exact peerHigh35BasePrime479 | exact peerHigh35BasePrime1303
  · decide +kernel
theorem peerHigh35PrimeP : peerHigh35P.Prime := peerHigh35BasePrime124827401
theorem peerHigh35PrimeQ : peerHigh35Q.Prime :=
  companion_pair_pocklington peerHigh35P 633 peerHigh35Q peerHigh35N 3 17028 peerHigh35PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh35Window : intervalExcluded (peerHigh35Q+1) peerHigh35U :=
  prime_power_adjacent_window_both peerHigh35Q 0 peerHigh35P 632 peerHigh35Q peerHigh35U 2 10
    peerHigh35PrimeQ peerHigh35PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh35Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh35U :=
  intervalExcluded_join _ peerHigh34U _ _ peerHigh34Interval peerHigh35Window (by decide +kernel)
theorem peerHigh35Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh35U :=
  intervalExcluded_join _ peerHigh34U _ _ (peerHigh34Joined h) peerHigh35Window (by decide +kernel)
#print axioms peerHigh35PrimeQ
#print axioms peerHigh35Window
#print axioms peerHigh35Interval
#print axioms peerHigh35Joined
end Erdos287
