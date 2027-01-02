import PeerHighWindow45
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh46P : Nat := 4449030626827343871419717
def peerHigh46H : Nat := peerHigh46P^208
def peerHigh46N : Nat := 20*peerHigh46H
def peerHigh46Q : Nat := peerHigh46N-1
def peerHigh46U : Nat := 13590*(peerHigh46Q/5000)
private theorem peerHigh46BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh46BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh46BasePrime1613 : Nat.Prime 1613 := by norm_num
private theorem peerHigh46BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh46BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh46BasePrime20443 : Nat.Prime 20443 := by norm_num
private theorem peerHigh46BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh46BasePrime89 : Nat.Prime 89 := by norm_num
private theorem peerHigh46BasePrime127 : Nat.Prime 127 := by norm_num
private theorem peerHigh46BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh46BasePrime310547 : Nat.Prime 310547 := by norm_num
private theorem peerHigh46BasePrime13664069 : Nat.Prime 13664069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(310547,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh46BasePrime2 | exact peerHigh46BasePrime11 | exact peerHigh46BasePrime310547
  · decide +kernel
private theorem peerHigh46BasePrime9266698314421 : Nat.Prime 9266698314421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(5,1),(89,1),(127,1),(13664069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh46BasePrime2 | exact peerHigh46BasePrime3 | exact peerHigh46BasePrime5 | exact peerHigh46BasePrime89 | exact peerHigh46BasePrime127 | exact peerHigh46BasePrime13664069
  · decide +kernel
private theorem peerHigh46BasePrime53042951819678380841 : Nat.Prime 53042951819678380841 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(7,1),(20443,1),(9266698314421,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh46BasePrime2 | exact peerHigh46BasePrime5 | exact peerHigh46BasePrime7 | exact peerHigh46BasePrime20443 | exact peerHigh46BasePrime9266698314421
  · decide +kernel
private theorem peerHigh46BasePrime4449030626827343871419717 : Nat.Prime 4449030626827343871419717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(1613,1),(53042951819678380841,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh46BasePrime2 | exact peerHigh46BasePrime13 | exact peerHigh46BasePrime1613 | exact peerHigh46BasePrime53042951819678380841
  · decide +kernel
theorem peerHigh46PrimeP : peerHigh46P.Prime := peerHigh46BasePrime4449030626827343871419717
theorem peerHigh46PrimeQ : peerHigh46Q.Prime :=
  companion_pair_pocklington peerHigh46P 208 peerHigh46Q peerHigh46N 4 17037 peerHigh46PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh46Window : intervalExcluded (peerHigh46Q+1) peerHigh46U :=
  prime_power_adjacent_window_both peerHigh46Q 0 peerHigh46P 207 peerHigh46Q peerHigh46U 2 54
    peerHigh46PrimeQ peerHigh46PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh46Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh46U :=
  intervalExcluded_join _ peerHigh45U _ _ peerHigh45Interval peerHigh46Window (by decide +kernel)
theorem peerHigh46Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh46U :=
  intervalExcluded_join _ peerHigh45U _ _ (peerHigh45Joined h) peerHigh46Window (by decide +kernel)
#print axioms peerHigh46PrimeQ
#print axioms peerHigh46Window
#print axioms peerHigh46Interval
#print axioms peerHigh46Joined
end Erdos287
