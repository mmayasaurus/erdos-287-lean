import PeerHighWindow48
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh49P : Nat := 16837819407352453
def peerHigh49H : Nat := peerHigh49P^316
def peerHigh49N : Nat := 12*peerHigh49H
def peerHigh49Q : Nat := peerHigh49N+1
def peerHigh49U : Nat := 13590*(peerHigh49N/5000)
private theorem peerHigh49BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh49BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh49BasePrime15359 : Nat.Prime 15359 := by norm_num
private theorem peerHigh49BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh49BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh49BasePrime9277 : Nat.Prime 9277 := by norm_num
private theorem peerHigh49BasePrime31973 : Nat.Prime 31973 := by norm_num
private theorem peerHigh49BasePrime91356964469 : Nat.Prime 91356964469 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(11,1),(9277,1),(31973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh49BasePrime2 | exact peerHigh49BasePrime7 | exact peerHigh49BasePrime11 | exact peerHigh49BasePrime9277 | exact peerHigh49BasePrime31973
  · decide +kernel
private theorem peerHigh49BasePrime16837819407352453 : Nat.Prime 16837819407352453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(15359,1),(91356964469,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh49BasePrime2 | exact peerHigh49BasePrime3 | exact peerHigh49BasePrime15359 | exact peerHigh49BasePrime91356964469
  · decide +kernel
theorem peerHigh49PrimeP : peerHigh49P.Prime := peerHigh49BasePrime16837819407352453
theorem peerHigh49PrimeQ : peerHigh49Q.Prime :=
  prime_power_pocklington_fast peerHigh49P 316 peerHigh49Q 2 peerHigh49PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh49Window : intervalExcluded (peerHigh49N+1) peerHigh49U :=
  prime_power_adjacent_window peerHigh49P 315 peerHigh49Q peerHigh49N peerHigh49U 32 2
    peerHigh49PrimeP peerHigh49PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh49Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh49U :=
  intervalExcluded_join _ peerHigh48U _ _ peerHigh48Interval peerHigh49Window (by decide +kernel)
theorem peerHigh49Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh49U :=
  intervalExcluded_join _ peerHigh48U _ _ (peerHigh48Joined h) peerHigh49Window (by decide +kernel)
#print axioms peerHigh49PrimeQ
#print axioms peerHigh49Window
#print axioms peerHigh49Interval
#print axioms peerHigh49Joined
end Erdos287
