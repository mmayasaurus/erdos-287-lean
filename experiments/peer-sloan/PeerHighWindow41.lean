import PeerHighWindow40
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh41P : Nat := 31757541617705155031791021
def peerHigh41H : Nat := peerHigh41P^201
def peerHigh41N : Nat := 16*peerHigh41H
def peerHigh41Q : Nat := peerHigh41N+1
def peerHigh41U : Nat := 13590*(peerHigh41N/5000)
private theorem peerHigh41BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh41BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh41BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh41BasePrime227993 : Nat.Prime 227993 := by norm_num
private theorem peerHigh41BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh41BasePrime353 : Nat.Prime 353 := by norm_num
private theorem peerHigh41BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh41BasePrime53 : Nat.Prime 53 := by norm_num
private theorem peerHigh41BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh41BasePrime10733 : Nat.Prime 10733 := by norm_num
private theorem peerHigh41BasePrime2468591 : Nat.Prime 2468591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(23,1),(10733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh41BasePrime2 | exact peerHigh41BasePrime5 | exact peerHigh41BasePrime23 | exact peerHigh41BasePrime10733
  · decide +kernel
private theorem peerHigh41BasePrime132667017523 : Nat.Prime 132667017523 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,2),(53,1),(2468591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh41BasePrime2 | exact peerHigh41BasePrime3 | exact peerHigh41BasePrime13 | exact peerHigh41BasePrime53 | exact peerHigh41BasePrime2468591
  · decide +kernel
private theorem peerHigh41BasePrime2321528995605505069 : Nat.Prime 2321528995605505069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,2),(3,6),(17,1),(353,1),(132667017523,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh41BasePrime2 | exact peerHigh41BasePrime3 | exact peerHigh41BasePrime17 | exact peerHigh41BasePrime353 | exact peerHigh41BasePrime132667017523
  · decide +kernel
private theorem peerHigh41BasePrime31757541617705155031791021 : Nat.Prime 31757541617705155031791021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(227993,1),(2321528995605505069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh41BasePrime2 | exact peerHigh41BasePrime3 | exact peerHigh41BasePrime5 | exact peerHigh41BasePrime227993 | exact peerHigh41BasePrime2321528995605505069
  · decide +kernel
theorem peerHigh41PrimeP : peerHigh41P.Prime := peerHigh41BasePrime31757541617705155031791021
theorem peerHigh41PrimeQ : peerHigh41Q.Prime :=
  prime_power_pocklington_fast peerHigh41P 201 peerHigh41Q 2 peerHigh41PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh41Window : intervalExcluded (peerHigh41N+1) peerHigh41U :=
  prime_power_adjacent_window peerHigh41P 200 peerHigh41Q peerHigh41N peerHigh41U 43 2
    peerHigh41PrimeP peerHigh41PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh41Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh41U :=
  intervalExcluded_join _ peerHigh40U _ _ peerHigh40Interval peerHigh41Window (by decide +kernel)
theorem peerHigh41Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh41U :=
  intervalExcluded_join _ peerHigh40U _ _ (peerHigh40Joined h) peerHigh41Window (by decide +kernel)
#print axioms peerHigh41PrimeQ
#print axioms peerHigh41Window
#print axioms peerHigh41Interval
#print axioms peerHigh41Joined
end Erdos287
