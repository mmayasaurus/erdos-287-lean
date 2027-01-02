import PeerHighWindow16
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh17P : Nat := 67587407
def peerHigh17H : Nat := peerHigh17P^654
def peerHigh17N : Nat := 6*peerHigh17H
def peerHigh17Q : Nat := peerHigh17N-1
def peerHigh17U : Nat := 13590*(peerHigh17Q/5000)
private theorem peerHigh17BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh17BasePrime107 : Nat.Prime 107 := by norm_num
private theorem peerHigh17BasePrime315829 : Nat.Prime 315829 := by norm_num
private theorem peerHigh17BasePrime67587407 : Nat.Prime 67587407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(107,1),(315829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh17BasePrime2 | exact peerHigh17BasePrime107 | exact peerHigh17BasePrime315829
  · decide +kernel
theorem peerHigh17PrimeP : peerHigh17P.Prime := peerHigh17BasePrime67587407
theorem peerHigh17PrimeQ : peerHigh17Q.Prime :=
  companion_pair_pocklington peerHigh17P 654 peerHigh17Q peerHigh17N 3 17015 peerHigh17PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh17Window : intervalExcluded (peerHigh17Q+1) peerHigh17U :=
  prime_power_adjacent_window_both peerHigh17Q 0 peerHigh17P 653 peerHigh17Q peerHigh17U 2 16
    peerHigh17PrimeQ peerHigh17PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh17Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh17U :=
  intervalExcluded_join _ peerHigh16U _ _ peerHigh16Interval peerHigh17Window (by decide +kernel)
theorem peerHigh17Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh17U :=
  intervalExcluded_join _ peerHigh16U _ _ (peerHigh16Joined h) peerHigh17Window (by decide +kernel)
#print axioms peerHigh17PrimeQ
#print axioms peerHigh17Window
#print axioms peerHigh17Interval
#print axioms peerHigh17Joined
end Erdos287
