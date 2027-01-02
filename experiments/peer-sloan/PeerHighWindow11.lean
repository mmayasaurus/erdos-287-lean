import PeerHighWindow10
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh11P : Nat := 34491865536135210967
def peerHigh11H : Nat := peerHigh11P^262
def peerHigh11N : Nat := 12*peerHigh11H
def peerHigh11Q : Nat := peerHigh11N-1
def peerHigh11U : Nat := 13590*(peerHigh11Q/5000)
private theorem peerHigh11BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh11BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh11BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh11BasePrime17 : Nat.Prime 17 := by norm_num
private theorem peerHigh11BasePrime25013 : Nat.Prime 25013 := by norm_num
private theorem peerHigh11BasePrime147859 : Nat.Prime 147859 := by norm_num
private theorem peerHigh11BasePrime359 : Nat.Prime 359 := by norm_num
private theorem peerHigh11BasePrime379 : Nat.Prime 379 := by norm_num
private theorem peerHigh11BasePrime13061857 : Nat.Prime 13061857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(359,1),(379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh11BasePrime2 | exact peerHigh11BasePrime3 | exact peerHigh11BasePrime359 | exact peerHigh11BasePrime379
  · decide +kernel
private theorem peerHigh11BasePrime34491865536135210967 : Nat.Prime 34491865536135210967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(17,1),(25013,1),(147859,1),(13061857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh11BasePrime2 | exact peerHigh11BasePrime3 | exact peerHigh11BasePrime7 | exact peerHigh11BasePrime17 | exact peerHigh11BasePrime25013 | exact peerHigh11BasePrime147859 | exact peerHigh11BasePrime13061857
  · decide +kernel
theorem peerHigh11PrimeP : peerHigh11P.Prime := peerHigh11BasePrime34491865536135210967
theorem peerHigh11PrimeQ : peerHigh11Q.Prime :=
  companion_pair_pocklington peerHigh11P 262 peerHigh11Q peerHigh11N 3 17010 peerHigh11PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh11Window : intervalExcluded (peerHigh11Q+1) peerHigh11U :=
  prime_power_adjacent_window_both peerHigh11Q 0 peerHigh11P 261 peerHigh11Q peerHigh11U 2 32
    peerHigh11PrimeQ peerHigh11PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh11Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh11U :=
  intervalExcluded_join _ peerHigh10U _ _ peerHigh10Interval peerHigh11Window (by decide +kernel)
theorem peerHigh11Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh11U :=
  intervalExcluded_join _ peerHigh10U _ _ (peerHigh10Joined h) peerHigh11Window (by decide +kernel)
#print axioms peerHigh11PrimeQ
#print axioms peerHigh11Window
#print axioms peerHigh11Interval
#print axioms peerHigh11Joined
end Erdos287
