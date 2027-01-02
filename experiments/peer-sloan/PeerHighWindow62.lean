import PeerHighWindow61
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh62P : Nat := 436136402754595560557039
def peerHigh62H : Nat := peerHigh62P^217
def peerHigh62N : Nat := 18*peerHigh62H
def peerHigh62Q : Nat := peerHigh62N-1
def peerHigh62U : Nat := 13590*(peerHigh62Q/5000)
private theorem peerHigh62BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh62BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh62BasePrime37 : Nat.Prime 37 := by norm_num
private theorem peerHigh62BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh62BasePrime92479 : Nat.Prime 92479 := by norm_num
private theorem peerHigh62BasePrime4993867 : Nat.Prime 4993867 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(92479,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh62BasePrime2 | exact peerHigh62BasePrime3 | exact peerHigh62BasePrime92479
  · decide +kernel
private theorem peerHigh62BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh62BasePrime107 : Nat.Prime 107 := by norm_num
private theorem peerHigh62BasePrime2521 : Nat.Prime 2521 := by norm_num
private theorem peerHigh62BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh62BasePrime81293 : Nat.Prime 81293 := by norm_num
private theorem peerHigh62BasePrime2438791 : Nat.Prime 2438791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(81293,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh62BasePrime2 | exact peerHigh62BasePrime3 | exact peerHigh62BasePrime5 | exact peerHigh62BasePrime81293
  · decide +kernel
private theorem peerHigh62BasePrime51312811358407 : Nat.Prime 51312811358407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(107,1),(2521,1),(2438791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh62BasePrime2 | exact peerHigh62BasePrime3 | exact peerHigh62BasePrime13 | exact peerHigh62BasePrime107 | exact peerHigh62BasePrime2521 | exact peerHigh62BasePrime2438791
  · decide +kernel
private theorem peerHigh62BasePrime436136402754595560557039 : Nat.Prime 436136402754595560557039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(23,1),(37,1),(4993867,1),(51312811358407,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh62BasePrime2 | exact peerHigh62BasePrime23 | exact peerHigh62BasePrime37 | exact peerHigh62BasePrime4993867 | exact peerHigh62BasePrime51312811358407
  · decide +kernel
theorem peerHigh62PrimeP : peerHigh62P.Prime := peerHigh62BasePrime436136402754595560557039
theorem peerHigh62PrimeQ : peerHigh62Q.Prime :=
  companion_pair_pocklington peerHigh62P 217 peerHigh62Q peerHigh62N 4 17046 peerHigh62PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh62Window : intervalExcluded (peerHigh62Q+1) peerHigh62U :=
  prime_power_adjacent_window_both peerHigh62Q 0 peerHigh62P 216 peerHigh62Q peerHigh62U 2 48
    peerHigh62PrimeQ peerHigh62PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh62Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh62U :=
  intervalExcluded_join _ peerHigh61U _ _ peerHigh61Interval peerHigh62Window (by decide +kernel)
theorem peerHigh62Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh62U :=
  intervalExcluded_join _ peerHigh61U _ _ (peerHigh61Joined h) peerHigh62Window (by decide +kernel)
#print axioms peerHigh62PrimeQ
#print axioms peerHigh62Window
#print axioms peerHigh62Interval
#print axioms peerHigh62Joined
end Erdos287
