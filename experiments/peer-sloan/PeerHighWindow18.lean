import PeerHighWindow17
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh18P : Nat := 1150073
def peerHigh18H : Nat := peerHigh18P^845
def peerHigh18N : Nat := 4*peerHigh18H
def peerHigh18Q : Nat := peerHigh18N-1
def peerHigh18U : Nat := 13590*(peerHigh18Q/5000)
private theorem peerHigh18BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh18BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh18BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh18BasePrime1867 : Nat.Prime 1867 := by norm_num
private theorem peerHigh18BasePrime1150073 : Nat.Prime 1150073 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(7,1),(11,1),(1867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh18BasePrime2 | exact peerHigh18BasePrime7 | exact peerHigh18BasePrime11 | exact peerHigh18BasePrime1867
  · decide +kernel
theorem peerHigh18PrimeP : peerHigh18P.Prime := peerHigh18BasePrime1150073
theorem peerHigh18PrimeQ : peerHigh18Q.Prime :=
  companion_pair_pocklington peerHigh18P 845 peerHigh18Q peerHigh18N 4 17016 peerHigh18PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh18Window : intervalExcluded (peerHigh18Q+1) peerHigh18U :=
  prime_power_adjacent_window_both peerHigh18Q 0 peerHigh18P 844 peerHigh18Q peerHigh18U 2 10
    peerHigh18PrimeQ peerHigh18PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh18Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh18U :=
  intervalExcluded_join _ peerHigh17U _ _ peerHigh17Interval peerHigh18Window (by decide +kernel)
theorem peerHigh18Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh18U :=
  intervalExcluded_join _ peerHigh17U _ _ (peerHigh17Joined h) peerHigh18Window (by decide +kernel)
#print axioms peerHigh18PrimeQ
#print axioms peerHigh18Window
#print axioms peerHigh18Interval
#print axioms peerHigh18Joined
end Erdos287
