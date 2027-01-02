import PeerHighWindow35
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh36P : Nat := 42042902603724632251143937
def peerHigh36H : Nat := peerHigh36P^200
def peerHigh36N : Nat := 14*peerHigh36H
def peerHigh36Q : Nat := peerHigh36N-1
def peerHigh36U : Nat := 13590*(peerHigh36Q/5000)
private theorem peerHigh36BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh36BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh36BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh36BasePrime659 : Nat.Prime 659 := by norm_num
private theorem peerHigh36BasePrime10313 : Nat.Prime 10313 := by norm_num
private theorem peerHigh36BasePrime18269 : Nat.Prime 18269 := by norm_num
private theorem peerHigh36BasePrime14827 : Nat.Prime 14827 := by norm_num
private theorem peerHigh36BasePrime708017 : Nat.Prime 708017 := by norm_num
private theorem peerHigh36BasePrime20995536119 : Nat.Prime 20995536119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(14827,1),(708017,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh36BasePrime2 | exact peerHigh36BasePrime14827 | exact peerHigh36BasePrime708017
  · decide +kernel
private theorem peerHigh36BasePrime42042902603724632251143937 : Nat.Prime 42042902603724632251143937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,8),(3,2),(7,1),(659,1),(10313,1),(18269,1),(20995536119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh36BasePrime2 | exact peerHigh36BasePrime3 | exact peerHigh36BasePrime7 | exact peerHigh36BasePrime659 | exact peerHigh36BasePrime10313 | exact peerHigh36BasePrime18269 | exact peerHigh36BasePrime20995536119
  · decide +kernel
theorem peerHigh36PrimeP : peerHigh36P.Prime := peerHigh36BasePrime42042902603724632251143937
theorem peerHigh36PrimeQ : peerHigh36Q.Prime :=
  companion_pair_pocklington peerHigh36P 200 peerHigh36Q peerHigh36N 3 17029 peerHigh36PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh36Window : intervalExcluded (peerHigh36Q+1) peerHigh36U :=
  prime_power_adjacent_window_both peerHigh36Q 0 peerHigh36P 199 peerHigh36Q peerHigh36U 2 38
    peerHigh36PrimeQ peerHigh36PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh36Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh36U :=
  intervalExcluded_join _ peerHigh35U _ _ peerHigh35Interval peerHigh36Window (by decide +kernel)
theorem peerHigh36Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh36U :=
  intervalExcluded_join _ peerHigh35U _ _ (peerHigh35Joined h) peerHigh36Window (by decide +kernel)
#print axioms peerHigh36PrimeQ
#print axioms peerHigh36Window
#print axioms peerHigh36Interval
#print axioms peerHigh36Joined
end Erdos287
