import PeerHighWindow28
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh29P : Nat := 55266031411
def peerHigh29H : Nat := peerHigh29P^477
def peerHigh29N : Nat := 2*peerHigh29H
def peerHigh29Q : Nat := peerHigh29N-1
def peerHigh29U : Nat := 13590*(peerHigh29Q/5000)
private theorem peerHigh29BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh29BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh29BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh29BasePrime11731 : Nat.Prime 11731 := by norm_num
private theorem peerHigh29BasePrime157037 : Nat.Prime 157037 := by norm_num
private theorem peerHigh29BasePrime55266031411 : Nat.Prime 55266031411 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(3,1),(5,1),(11731,1),(157037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh29BasePrime2 | exact peerHigh29BasePrime3 | exact peerHigh29BasePrime5 | exact peerHigh29BasePrime11731 | exact peerHigh29BasePrime157037
  · decide +kernel
theorem peerHigh29PrimeP : peerHigh29P.Prime := peerHigh29BasePrime55266031411
theorem peerHigh29PrimeQ : peerHigh29Q.Prime :=
  companion_pair_pocklington peerHigh29P 477 peerHigh29Q peerHigh29N 6 17025 peerHigh29PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh29Window : intervalExcluded (peerHigh29Q+1) peerHigh29U :=
  prime_power_adjacent_window_both peerHigh29Q 0 peerHigh29P 476 peerHigh29Q peerHigh29U 2 5
    peerHigh29PrimeQ peerHigh29PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh29Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh29U :=
  intervalExcluded_join _ peerHigh28U _ _ peerHigh28Interval peerHigh29Window (by decide +kernel)
theorem peerHigh29Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh29U :=
  intervalExcluded_join _ peerHigh28U _ _ (peerHigh28Joined h) peerHigh29Window (by decide +kernel)
#print axioms peerHigh29PrimeQ
#print axioms peerHigh29Window
#print axioms peerHigh29Interval
#print axioms peerHigh29Joined
end Erdos287
