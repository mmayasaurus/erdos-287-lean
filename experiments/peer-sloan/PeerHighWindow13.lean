import PeerHighWindow12
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh13P : Nat := 1270120127993
def peerHigh13H : Nat := peerHigh13P^423
def peerHigh13N : Nat := 4*peerHigh13H
def peerHigh13Q : Nat := peerHigh13N-1
def peerHigh13U : Nat := 13590*(peerHigh13Q/5000)
private theorem peerHigh13BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh13BasePrime31 : Nat.Prime 31 := by norm_num
private theorem peerHigh13BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh13BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh13BasePrime67 : Nat.Prime 67 := by norm_num
private theorem peerHigh13BasePrime509 : Nat.Prime 509 := by norm_num
private theorem peerHigh13BasePrime5121452129 : Nat.Prime 5121452129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(13,1),(19,2),(67,1),(509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh13BasePrime2 | exact peerHigh13BasePrime13 | exact peerHigh13BasePrime19 | exact peerHigh13BasePrime67 | exact peerHigh13BasePrime509
  · decide +kernel
private theorem peerHigh13BasePrime1270120127993 : Nat.Prime 1270120127993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(31,1),(5121452129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh13BasePrime2 | exact peerHigh13BasePrime31 | exact peerHigh13BasePrime5121452129
  · decide +kernel
theorem peerHigh13PrimeP : peerHigh13P.Prime := peerHigh13BasePrime1270120127993
theorem peerHigh13PrimeQ : peerHigh13Q.Prime :=
  companion_pair_pocklington peerHigh13P 423 peerHigh13Q peerHigh13N 3 17012 peerHigh13PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh13Window : intervalExcluded (peerHigh13Q+1) peerHigh13U :=
  prime_power_adjacent_window_both peerHigh13Q 0 peerHigh13P 422 peerHigh13Q peerHigh13U 2 10
    peerHigh13PrimeQ peerHigh13PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh13Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh13U :=
  intervalExcluded_join _ peerHigh12U _ _ peerHigh12Interval peerHigh13Window (by decide +kernel)
theorem peerHigh13Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh13U :=
  intervalExcluded_join _ peerHigh12U _ _ (peerHigh12Joined h) peerHigh13Window (by decide +kernel)
#print axioms peerHigh13PrimeQ
#print axioms peerHigh13Window
#print axioms peerHigh13Interval
#print axioms peerHigh13Joined
end Erdos287
