import PeerHighWindow51
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh52P : Nat := 5235879052890131676737108669
def peerHigh52H : Nat := peerHigh52P^185
def peerHigh52N : Nat := 18*peerHigh52H
def peerHigh52Q : Nat := peerHigh52N-1
def peerHigh52U : Nat := 13590*(peerHigh52Q/5000)
private theorem peerHigh52BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh52BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh52BasePrime283 : Nat.Prime 283 := by norm_num
private theorem peerHigh52BasePrime523 : Nat.Prime 523 := by norm_num
private theorem peerHigh52BasePrime1109 : Nat.Prime 1109 := by norm_num
private theorem peerHigh52BasePrime2281 : Nat.Prime 2281 := by norm_num
private theorem peerHigh52BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh52BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh52BasePrime191 : Nat.Prime 191 := by norm_num
private theorem peerHigh52BasePrime43 : Nat.Prime 43 := by norm_num
private theorem peerHigh52BasePrime4349 : Nat.Prime 4349 := by norm_num
private theorem peerHigh52BasePrime20563 : Nat.Prime 20563 := by norm_num
private theorem peerHigh52BasePrime7690849883 : Nat.Prime 7690849883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(43,1),(4349,1),(20563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh52BasePrime2 | exact peerHigh52BasePrime43 | exact peerHigh52BasePrime4349 | exact peerHigh52BasePrime20563
  · decide +kernel
private theorem peerHigh52BasePrime499443791402021 : Nat.Prime 499443791402021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(17,1),(191,1),(7690849883,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh52BasePrime2 | exact peerHigh52BasePrime5 | exact peerHigh52BasePrime17 | exact peerHigh52BasePrime191 | exact peerHigh52BasePrime7690849883
  · decide +kernel
private theorem peerHigh52BasePrime5235879052890131676737108669 : Nat.Prime 5235879052890131676737108669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(283,1),(523,1),(1109,1),(2281,1),(499443791402021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh52BasePrime2 | exact peerHigh52BasePrime7 | exact peerHigh52BasePrime283 | exact peerHigh52BasePrime523 | exact peerHigh52BasePrime1109 | exact peerHigh52BasePrime2281 | exact peerHigh52BasePrime499443791402021
  · decide +kernel
theorem peerHigh52PrimeP : peerHigh52P.Prime := peerHigh52BasePrime5235879052890131676737108669
theorem peerHigh52PrimeQ : peerHigh52Q.Prime :=
  companion_pair_pocklington peerHigh52P 185 peerHigh52Q peerHigh52N 4 17041 peerHigh52PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh52Window : intervalExcluded (peerHigh52Q+1) peerHigh52U :=
  prime_power_adjacent_window_both peerHigh52Q 0 peerHigh52P 184 peerHigh52Q peerHigh52U 2 48
    peerHigh52PrimeQ peerHigh52PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh52Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh52U :=
  intervalExcluded_join _ peerHigh51U _ _ peerHigh51Interval peerHigh52Window (by decide +kernel)
theorem peerHigh52Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh52U :=
  intervalExcluded_join _ peerHigh51U _ _ (peerHigh51Joined h) peerHigh52Window (by decide +kernel)
#print axioms peerHigh52PrimeQ
#print axioms peerHigh52Window
#print axioms peerHigh52Interval
#print axioms peerHigh52Joined
end Erdos287
