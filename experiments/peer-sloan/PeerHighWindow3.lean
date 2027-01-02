import PeerHighWindow2
import MatrixPowMod
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh3P : Nat := 25139797536654799
def peerHigh3H : Nat := peerHigh3P^312
def peerHigh3N : Nat := 12*peerHigh3H
def peerHigh3Q : Nat := peerHigh3N-1
def peerHigh3U : Nat := 13590*(peerHigh3Q/5000)
private theorem peerHigh3BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh3BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh3BasePrime487 : Nat.Prime 487 := by norm_num
private theorem peerHigh3BasePrime20639 : Nat.Prime 20639 := by norm_num
private theorem peerHigh3BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh3BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh3BasePrime31 : Nat.Prime 31 := by norm_num
private theorem peerHigh3BasePrime41 : Nat.Prime 41 := by norm_num
private theorem peerHigh3BasePrime416862581 : Nat.Prime 416862581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(23,2),(31,2),(41,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh3BasePrime2 | exact peerHigh3BasePrime5 | exact peerHigh3BasePrime23 | exact peerHigh3BasePrime31 | exact peerHigh3BasePrime41
  · decide +kernel
private theorem peerHigh3BasePrime25139797536654799 : Nat.Prime 25139797536654799 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(487,1),(20639,1),(416862581,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh3BasePrime2 | exact peerHigh3BasePrime3 | exact peerHigh3BasePrime487 | exact peerHigh3BasePrime20639 | exact peerHigh3BasePrime416862581
  · decide +kernel
theorem peerHigh3PrimeP : peerHigh3P.Prime := peerHigh3BasePrime25139797536654799
theorem peerHigh3PrimeQ : peerHigh3Q.Prime :=
  matrix_pocklington_fast peerHigh3P 312 peerHigh3Q peerHigh3N 5 17003 peerHigh3PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh3Window : intervalExcluded (peerHigh3Q+1) peerHigh3U :=
  prime_power_adjacent_window_both peerHigh3Q 0 peerHigh3P 311 peerHigh3Q peerHigh3U 2 32
    peerHigh3PrimeQ peerHigh3PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh3Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh3U :=
  intervalExcluded_join _ peerHigh2U _ _ peerHigh2Interval peerHigh3Window (by decide +kernel)
theorem peerHigh3Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh3U :=
  intervalExcluded_join _ peerHigh2U _ _ (peerHigh2Joined h) peerHigh3Window (by decide +kernel)
#print axioms peerHigh3PrimeQ
#print axioms peerHigh3Window
#print axioms peerHigh3Interval
#print axioms peerHigh3Joined
end Erdos287
