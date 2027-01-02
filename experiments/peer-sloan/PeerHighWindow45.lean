import PeerHighWindow44
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh45P : Nat := 143657875714350651934964759
def peerHigh45H : Nat := peerHigh45P^196
def peerHigh45N : Nat := 20*peerHigh45H
def peerHigh45Q : Nat := peerHigh45N-1
def peerHigh45U : Nat := 13590*(peerHigh45Q/5000)
private theorem peerHigh45BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh45BasePrime4637 : Nat.Prime 4637 := by norm_num
private theorem peerHigh45BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh45BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh45BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh45BasePrime329009 : Nat.Prime 329009 := by norm_num
private theorem peerHigh45BasePrime29610811 : Nat.Prime 29610811 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,2),(5,1),(329009,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime3 | exact peerHigh45BasePrime5 | exact peerHigh45BasePrime329009
  · decide +kernel
private theorem peerHigh45BasePrime177664867 : Nat.Prime 177664867 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(29610811,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime3 | exact peerHigh45BasePrime29610811
  · decide +kernel
private theorem peerHigh45BasePrime6040605479 : Nat.Prime 6040605479 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=29) (factorization:=[(2,1),(17,1),(177664867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime17 | exact peerHigh45BasePrime177664867
  · decide +kernel
private theorem peerHigh45BasePrime43 : Nat.Prime 43 := by norm_num
private theorem peerHigh45BasePrime57097 : Nat.Prime 57097 := by norm_num
private theorem peerHigh45BasePrime186364609 : Nat.Prime 186364609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,6),(3,1),(17,1),(57097,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime3 | exact peerHigh45BasePrime17 | exact peerHigh45BasePrime57097
  · decide +kernel
private theorem peerHigh45BasePrime80136781871 : Nat.Prime 80136781871 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(43,1),(186364609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime5 | exact peerHigh45BasePrime43 | exact peerHigh45BasePrime186364609
  · decide +kernel
private theorem peerHigh45BasePrime2564377019873 : Nat.Prime 2564377019873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(80136781871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime80136781871
  · decide +kernel
private theorem peerHigh45BasePrime143657875714350651934964759 : Nat.Prime 143657875714350651934964759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(4637,1),(6040605479,1),(2564377019873,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh45BasePrime2 | exact peerHigh45BasePrime4637 | exact peerHigh45BasePrime6040605479 | exact peerHigh45BasePrime2564377019873
  · decide +kernel
theorem peerHigh45PrimeP : peerHigh45P.Prime := peerHigh45BasePrime143657875714350651934964759
theorem peerHigh45PrimeQ : peerHigh45Q.Prime :=
  companion_pair_pocklington peerHigh45P 196 peerHigh45Q peerHigh45N 4 17037 peerHigh45PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh45Window : intervalExcluded (peerHigh45Q+1) peerHigh45U :=
  prime_power_adjacent_window_both peerHigh45Q 0 peerHigh45P 195 peerHigh45Q peerHigh45U 2 54
    peerHigh45PrimeQ peerHigh45PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh45Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh45U :=
  intervalExcluded_join _ peerHigh44U _ _ peerHigh44Interval peerHigh45Window (by decide +kernel)
theorem peerHigh45Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh45U :=
  intervalExcluded_join _ peerHigh44U _ _ (peerHigh44Joined h) peerHigh45Window (by decide +kernel)
#print axioms peerHigh45PrimeQ
#print axioms peerHigh45Window
#print axioms peerHigh45Interval
#print axioms peerHigh45Joined
end Erdos287
