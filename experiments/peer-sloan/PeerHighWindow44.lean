import PeerHighWindow43
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh44P : Nat := 44022370201723993591
def peerHigh44H : Nat := peerHigh44P^261
def peerHigh44N : Nat := 12*peerHigh44H
def peerHigh44Q : Nat := peerHigh44N-1
def peerHigh44U : Nat := 13590*(peerHigh44Q/5000)
private theorem peerHigh44BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh44BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh44BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh44BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh44BasePrime61 : Nat.Prime 61 := by norm_num
private theorem peerHigh44BasePrime3347 : Nat.Prime 3347 := by norm_num
private theorem peerHigh44BasePrime5297 : Nat.Prime 5297 := by norm_num
private theorem peerHigh44BasePrime119653 : Nat.Prime 119653 := by norm_num
private theorem peerHigh44BasePrime3802811647 : Nat.Prime 3802811647 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(5297,1),(119653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh44BasePrime2 | exact peerHigh44BasePrime3 | exact peerHigh44BasePrime5297 | exact peerHigh44BasePrime119653
  · decide +kernel
private theorem peerHigh44BasePrime381840317475271 : Nat.Prime 381840317475271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(3347,1),(3802811647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh44BasePrime2 | exact peerHigh44BasePrime3 | exact peerHigh44BasePrime5 | exact peerHigh44BasePrime3347 | exact peerHigh44BasePrime3802811647
  · decide +kernel
private theorem peerHigh44BasePrime44022370201723993591 : Nat.Prime 44022370201723993591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,3),(5,1),(7,1),(61,1),(381840317475271,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh44BasePrime2 | exact peerHigh44BasePrime3 | exact peerHigh44BasePrime5 | exact peerHigh44BasePrime7 | exact peerHigh44BasePrime61 | exact peerHigh44BasePrime381840317475271
  · decide +kernel
theorem peerHigh44PrimeP : peerHigh44P.Prime := peerHigh44BasePrime44022370201723993591
theorem peerHigh44PrimeQ : peerHigh44Q.Prime :=
  companion_pair_pocklington peerHigh44P 261 peerHigh44Q peerHigh44N 5 17037 peerHigh44PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh44Window : intervalExcluded (peerHigh44Q+1) peerHigh44U :=
  prime_power_adjacent_window_both peerHigh44Q 0 peerHigh44P 260 peerHigh44Q peerHigh44U 2 32
    peerHigh44PrimeQ peerHigh44PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh44Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh44U :=
  intervalExcluded_join _ peerHigh43U _ _ peerHigh43Interval peerHigh44Window (by decide +kernel)
theorem peerHigh44Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh44U :=
  intervalExcluded_join _ peerHigh43U _ _ (peerHigh43Joined h) peerHigh44Window (by decide +kernel)
#print axioms peerHigh44PrimeQ
#print axioms peerHigh44Window
#print axioms peerHigh44Interval
#print axioms peerHigh44Joined
end Erdos287
