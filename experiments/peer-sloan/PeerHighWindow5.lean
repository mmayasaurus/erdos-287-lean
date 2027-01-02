import PeerHighWindow4
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh5P : Nat := 1247013643631869
def peerHigh5H : Nat := peerHigh5P^339
def peerHigh5N : Nat := 10*peerHigh5H
def peerHigh5Q : Nat := peerHigh5N+1
def peerHigh5U : Nat := 13590*(peerHigh5N/5000)
private theorem peerHigh5BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh5BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh5BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh5BasePrime67 : Nat.Prime 67 := by norm_num
private theorem peerHigh5BasePrime31 : Nat.Prime 31 := by norm_num
private theorem peerHigh5BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh5BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh5BasePrime53 : Nat.Prime 53 := by norm_num
private theorem peerHigh5BasePrime1801 : Nat.Prime 1801 := by norm_num
private theorem peerHigh5BasePrime99271121 : Nat.Prime 99271121 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(13,1),(53,1),(1801,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh5BasePrime2 | exact peerHigh5BasePrime5 | exact peerHigh5BasePrime13 | exact peerHigh5BasePrime53 | exact peerHigh5BasePrime1801
  · decide +kernel
private theorem peerHigh5BasePrime24619238009 : Nat.Prime 24619238009 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(31,1),(99271121,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh5BasePrime2 | exact peerHigh5BasePrime31 | exact peerHigh5BasePrime99271121
  · decide +kernel
private theorem peerHigh5BasePrime1247013643631869 : Nat.Prime 1247013643631869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(7,1),(67,1),(24619238009,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh5BasePrime2 | exact peerHigh5BasePrime3 | exact peerHigh5BasePrime7 | exact peerHigh5BasePrime67 | exact peerHigh5BasePrime24619238009
  · decide +kernel
theorem peerHigh5PrimeP : peerHigh5P.Prime := peerHigh5BasePrime1247013643631869
theorem peerHigh5PrimeQ : peerHigh5Q.Prime :=
  prime_power_pocklington_fast peerHigh5P 339 peerHigh5Q 2 peerHigh5PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh5Window : intervalExcluded (peerHigh5N+1) peerHigh5U :=
  prime_power_adjacent_window peerHigh5P 338 peerHigh5Q peerHigh5N peerHigh5U 27 2
    peerHigh5PrimeP peerHigh5PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh5Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh5U :=
  intervalExcluded_join _ peerHigh4U _ _ peerHigh4Interval peerHigh5Window (by decide +kernel)
theorem peerHigh5Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh5U :=
  intervalExcluded_join _ peerHigh4U _ _ (peerHigh4Joined h) peerHigh5Window (by decide +kernel)
#print axioms peerHigh5PrimeQ
#print axioms peerHigh5Window
#print axioms peerHigh5Interval
#print axioms peerHigh5Joined
end Erdos287
