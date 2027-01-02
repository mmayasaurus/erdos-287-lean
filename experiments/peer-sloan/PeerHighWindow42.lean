import PeerHighWindow41
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh42P : Nat := 1122576451811613107
def peerHigh42H : Nat := peerHigh42P^284
def peerHigh42N : Nat := 14*peerHigh42H
def peerHigh42Q : Nat := peerHigh42N-1
def peerHigh42U : Nat := 13590*(peerHigh42Q/5000)
private theorem peerHigh42BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh42BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh42BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh42BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh42BasePrime83 : Nat.Prime 83 := by norm_num
private theorem peerHigh42BasePrime23993 : Nat.Prime 23993 := by norm_num
private theorem peerHigh42BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh42BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh42BasePrime131 : Nat.Prime 131 := by norm_num
private theorem peerHigh42BasePrime2531 : Nat.Prime 2531 := by norm_num
private theorem peerHigh42BasePrime9946831 : Nat.Prime 9946831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(131,1),(2531,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh42BasePrime2 | exact peerHigh42BasePrime3 | exact peerHigh42BasePrime5 | exact peerHigh42BasePrime131 | exact peerHigh42BasePrime2531
  · decide +kernel
private theorem peerHigh42BasePrime159149297 : Nat.Prime 159149297 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(9946831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh42BasePrime2 | exact peerHigh42BasePrime9946831
  · decide +kernel
private theorem peerHigh42BasePrime1122576451811613107 : Nat.Prime 1122576451811613107 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(11,1),(23,1),(83,1),(23993,1),(159149297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh42BasePrime2 | exact peerHigh42BasePrime7 | exact peerHigh42BasePrime11 | exact peerHigh42BasePrime23 | exact peerHigh42BasePrime83 | exact peerHigh42BasePrime23993 | exact peerHigh42BasePrime159149297
  · decide +kernel
theorem peerHigh42PrimeP : peerHigh42P.Prime := peerHigh42BasePrime1122576451811613107
theorem peerHigh42PrimeQ : peerHigh42Q.Prime :=
  companion_pair_pocklington peerHigh42P 284 peerHigh42Q peerHigh42N 3 17034 peerHigh42PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh42Window : intervalExcluded (peerHigh42Q+1) peerHigh42U :=
  prime_power_adjacent_window_both peerHigh42Q 0 peerHigh42P 283 peerHigh42Q peerHigh42U 2 38
    peerHigh42PrimeQ peerHigh42PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh42Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh42U :=
  intervalExcluded_join _ peerHigh41U _ _ peerHigh41Interval peerHigh42Window (by decide +kernel)
theorem peerHigh42Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh42U :=
  intervalExcluded_join _ peerHigh41U _ _ (peerHigh41Joined h) peerHigh42Window (by decide +kernel)
#print axioms peerHigh42PrimeQ
#print axioms peerHigh42Window
#print axioms peerHigh42Interval
#print axioms peerHigh42Joined
end Erdos287
