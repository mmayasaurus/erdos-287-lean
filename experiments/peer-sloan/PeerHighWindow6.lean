import PeerHighWindow5
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh6P : Nat := 2665441729
def peerHigh6H : Nat := peerHigh6P^543
def peerHigh6N : Nat := 4*peerHigh6H
def peerHigh6Q : Nat := peerHigh6N+1
def peerHigh6U : Nat := 13590*(peerHigh6N/5000)
private theorem peerHigh6BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh6BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh6BasePrime367 : Nat.Prime 367 := by norm_num
private theorem peerHigh6BasePrime467 : Nat.Prime 467 := by norm_num
private theorem peerHigh6BasePrime2665441729 : Nat.Prime 2665441729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,6),(3,5),(367,1),(467,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh6BasePrime2 | exact peerHigh6BasePrime3 | exact peerHigh6BasePrime367 | exact peerHigh6BasePrime467
  · decide +kernel
theorem peerHigh6PrimeP : peerHigh6P.Prime := peerHigh6BasePrime2665441729
theorem peerHigh6PrimeQ : peerHigh6Q.Prime :=
  prime_power_pocklington_fast peerHigh6P 543 peerHigh6Q 2 peerHigh6PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh6Window : intervalExcluded (peerHigh6N+1) peerHigh6U :=
  prime_power_adjacent_window peerHigh6P 542 peerHigh6Q peerHigh6N peerHigh6U 10 2
    peerHigh6PrimeP peerHigh6PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh6Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh6U :=
  intervalExcluded_join _ peerHigh5U _ _ peerHigh5Interval peerHigh6Window (by decide +kernel)
theorem peerHigh6Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh6U :=
  intervalExcluded_join _ peerHigh5U _ _ (peerHigh5Joined h) peerHigh6Window (by decide +kernel)
#print axioms peerHigh6PrimeQ
#print axioms peerHigh6Window
#print axioms peerHigh6Interval
#print axioms peerHigh6Joined
end Erdos287
