import PeerHighWindow15
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh16P : Nat := 1733064500167333
def peerHigh16H : Nat := peerHigh16P^336
def peerHigh16N : Nat := 12*peerHigh16H
def peerHigh16Q : Nat := peerHigh16N-1
def peerHigh16U : Nat := 13590*(peerHigh16Q/5000)
private theorem peerHigh16BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh16BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh16BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh16BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh16BasePrime67 : Nat.Prime 67 := by norm_num
private theorem peerHigh16BasePrime2767771 : Nat.Prime 2767771 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,5),(5,1),(17,1),(67,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh16BasePrime2 | exact peerHigh16BasePrime3 | exact peerHigh16BasePrime5 | exact peerHigh16BasePrime17 | exact peerHigh16BasePrime67
  · decide +kernel
private theorem peerHigh16BasePrime173933 : Nat.Prime 173933 := by norm_num
private theorem peerHigh16BasePrime5217991 : Nat.Prime 5217991 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(173933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh16BasePrime2 | exact peerHigh16BasePrime3 | exact peerHigh16BasePrime5 | exact peerHigh16BasePrime173933
  · decide +kernel
private theorem peerHigh16BasePrime144422041680611 : Nat.Prime 144422041680611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(2767771,1),(5217991,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh16BasePrime2 | exact peerHigh16BasePrime5 | exact peerHigh16BasePrime2767771 | exact peerHigh16BasePrime5217991
  · decide +kernel
private theorem peerHigh16BasePrime1733064500167333 : Nat.Prime 1733064500167333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(144422041680611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh16BasePrime2 | exact peerHigh16BasePrime3 | exact peerHigh16BasePrime144422041680611
  · decide +kernel
theorem peerHigh16PrimeP : peerHigh16P.Prime := peerHigh16BasePrime1733064500167333
theorem peerHigh16PrimeQ : peerHigh16Q.Prime :=
  companion_pair_pocklington peerHigh16P 336 peerHigh16Q peerHigh16N 5 17014 peerHigh16PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh16Window : intervalExcluded (peerHigh16Q+1) peerHigh16U :=
  prime_power_adjacent_window_both peerHigh16Q 0 peerHigh16P 335 peerHigh16Q peerHigh16U 2 32
    peerHigh16PrimeQ peerHigh16PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh16Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh16U :=
  intervalExcluded_join _ peerHigh15U _ _ peerHigh15Interval peerHigh16Window (by decide +kernel)
theorem peerHigh16Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh16U :=
  intervalExcluded_join _ peerHigh15U _ _ (peerHigh15Joined h) peerHigh16Window (by decide +kernel)
#print axioms peerHigh16PrimeQ
#print axioms peerHigh16Window
#print axioms peerHigh16Interval
#print axioms peerHigh16Joined
end Erdos287
