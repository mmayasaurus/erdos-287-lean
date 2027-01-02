import PeerHighWindow18
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh19P : Nat := 213035699
def peerHigh19H : Nat := peerHigh19P^615
def peerHigh19N : Nat := 2*peerHigh19H
def peerHigh19Q : Nat := peerHigh19N+1
def peerHigh19U : Nat := 13590*(peerHigh19N/5000)
private theorem peerHigh19BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh19BasePrime631 : Nat.Prime 631 := by norm_num
private theorem peerHigh19BasePrime21101 : Nat.Prime 21101 := by norm_num
private theorem peerHigh19BasePrime106517849 : Nat.Prime 106517849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(631,1),(21101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh19BasePrime2 | exact peerHigh19BasePrime631 | exact peerHigh19BasePrime21101
  · decide +kernel
private theorem peerHigh19BasePrime213035699 : Nat.Prime 213035699 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(106517849,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh19BasePrime2 | exact peerHigh19BasePrime106517849
  · decide +kernel
theorem peerHigh19PrimeP : peerHigh19P.Prime := peerHigh19BasePrime213035699
theorem peerHigh19PrimeQ : peerHigh19Q.Prime :=
  prime_power_pocklington_fast peerHigh19P 615 peerHigh19Q 2 peerHigh19PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh19Window : intervalExcluded (peerHigh19N+1) peerHigh19U :=
  prime_power_adjacent_window peerHigh19P 614 peerHigh19Q peerHigh19N peerHigh19U 5 2
    peerHigh19PrimeP peerHigh19PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh19Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh19U :=
  intervalExcluded_join _ peerHigh18U _ _ peerHigh18Interval peerHigh19Window (by decide +kernel)
theorem peerHigh19Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh19U :=
  intervalExcluded_join _ peerHigh18U _ _ (peerHigh18Joined h) peerHigh19Window (by decide +kernel)
#print axioms peerHigh19PrimeQ
#print axioms peerHigh19Window
#print axioms peerHigh19Interval
#print axioms peerHigh19Joined
end Erdos287
