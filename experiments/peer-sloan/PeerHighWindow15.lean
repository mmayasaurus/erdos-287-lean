import PeerHighWindow14
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh15P : Nat := 454578913438052731
def peerHigh15H : Nat := peerHigh15P^290
def peerHigh15N : Nat := 2*peerHigh15H
def peerHigh15Q : Nat := peerHigh15N-1
def peerHigh15U : Nat := 13590*(peerHigh15Q/5000)
private theorem peerHigh15BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh15BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh15BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh15BasePrime281 : Nat.Prime 281 := by norm_num
private theorem peerHigh15BasePrime36493 : Nat.Prime 36493 := by norm_num
private theorem peerHigh15BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh15BasePrime977 : Nat.Prime 977 := by norm_num
private theorem peerHigh15BasePrime13267 : Nat.Prime 13267 := by norm_num
private theorem peerHigh15BasePrime1477651927 : Nat.Prime 1477651927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(977,1),(13267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh15BasePrime2 | exact peerHigh15BasePrime3 | exact peerHigh15BasePrime19 | exact peerHigh15BasePrime977 | exact peerHigh15BasePrime13267
  · decide +kernel
private theorem peerHigh15BasePrime454578913438052731 : Nat.Prime 454578913438052731 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(281,1),(36493,1),(1477651927,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh15BasePrime2 | exact peerHigh15BasePrime3 | exact peerHigh15BasePrime5 | exact peerHigh15BasePrime281 | exact peerHigh15BasePrime36493 | exact peerHigh15BasePrime1477651927
  · decide +kernel
theorem peerHigh15PrimeP : peerHigh15P.Prime := peerHigh15BasePrime454578913438052731
theorem peerHigh15PrimeQ : peerHigh15Q.Prime :=
  companion_pair_pocklington peerHigh15P 290 peerHigh15Q peerHigh15N 15 17013 peerHigh15PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh15Window : intervalExcluded (peerHigh15Q+1) peerHigh15U :=
  prime_power_adjacent_window_both peerHigh15Q 0 peerHigh15P 289 peerHigh15Q peerHigh15U 2 5
    peerHigh15PrimeQ peerHigh15PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh15Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh15U :=
  intervalExcluded_join _ peerHigh14U _ _ peerHigh14Interval peerHigh15Window (by decide +kernel)
theorem peerHigh15Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh15U :=
  intervalExcluded_join _ peerHigh14U _ _ (peerHigh14Joined h) peerHigh15Window (by decide +kernel)
#print axioms peerHigh15PrimeQ
#print axioms peerHigh15Window
#print axioms peerHigh15Interval
#print axioms peerHigh15Joined
end Erdos287
