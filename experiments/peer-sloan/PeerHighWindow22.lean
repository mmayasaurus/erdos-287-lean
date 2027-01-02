import PeerHighWindow21
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh22P : Nat := 1460143
def peerHigh22H : Nat := peerHigh22P^831
def peerHigh22N : Nat := 2*peerHigh22H
def peerHigh22Q : Nat := peerHigh22N-1
def peerHigh22U : Nat := 13590*(peerHigh22Q/5000)
private theorem peerHigh22BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh22BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh22BasePrime81119 : Nat.Prime 81119 := by norm_num
private theorem peerHigh22BasePrime1460143 : Nat.Prime 1460143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,2),(81119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh22BasePrime2 | exact peerHigh22BasePrime3 | exact peerHigh22BasePrime81119
  · decide +kernel
theorem peerHigh22PrimeP : peerHigh22P.Prime := peerHigh22BasePrime1460143
theorem peerHigh22PrimeQ : peerHigh22Q.Prime :=
  companion_pair_pocklington peerHigh22P 831 peerHigh22Q peerHigh22N 3 17019 peerHigh22PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh22Window : intervalExcluded (peerHigh22Q+1) peerHigh22U :=
  prime_power_adjacent_window_both peerHigh22Q 0 peerHigh22P 830 peerHigh22Q peerHigh22U 2 5
    peerHigh22PrimeQ peerHigh22PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh22Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh22U :=
  intervalExcluded_join _ peerHigh21U _ _ peerHigh21Interval peerHigh22Window (by decide +kernel)
theorem peerHigh22Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh22U :=
  intervalExcluded_join _ peerHigh21U _ _ (peerHigh21Joined h) peerHigh22Window (by decide +kernel)
#print axioms peerHigh22PrimeQ
#print axioms peerHigh22Window
#print axioms peerHigh22Interval
#print axioms peerHigh22Joined
end Erdos287
