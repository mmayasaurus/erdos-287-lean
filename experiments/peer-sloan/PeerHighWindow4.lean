import PeerHighWindow3
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh4P : Nat := 187187348783
def peerHigh4H : Nat := peerHigh4P^454
def peerHigh4N : Nat := 4*peerHigh4H
def peerHigh4Q : Nat := peerHigh4N+1
def peerHigh4U : Nat := 13590*(peerHigh4N/5000)
private theorem peerHigh4BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh4BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh4BasePrime61 : Nat.Prime 61 := by norm_num
private theorem peerHigh4BasePrime89 : Nat.Prime 89 := by norm_num
private theorem peerHigh4BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh4BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh4BasePrime337 : Nat.Prime 337 := by norm_num
private theorem peerHigh4BasePrime2462797 : Nat.Prime 2462797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(7,1),(29,1),(337,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh4BasePrime2 | exact peerHigh4BasePrime3 | exact peerHigh4BasePrime7 | exact peerHigh4BasePrime29 | exact peerHigh4BasePrime337
  · decide +kernel
private theorem peerHigh4BasePrime187187348783 : Nat.Prime 187187348783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(61,1),(89,1),(2462797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh4BasePrime2 | exact peerHigh4BasePrime7 | exact peerHigh4BasePrime61 | exact peerHigh4BasePrime89 | exact peerHigh4BasePrime2462797
  · decide +kernel
theorem peerHigh4PrimeP : peerHigh4P.Prime := peerHigh4BasePrime187187348783
theorem peerHigh4PrimeQ : peerHigh4Q.Prime :=
  prime_power_pocklington_fast peerHigh4P 454 peerHigh4Q 2 peerHigh4PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh4Window : intervalExcluded (peerHigh4N+1) peerHigh4U :=
  prime_power_adjacent_window peerHigh4P 453 peerHigh4Q peerHigh4N peerHigh4U 10 2
    peerHigh4PrimeP peerHigh4PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh4Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh4U :=
  intervalExcluded_join _ peerHigh3U _ _ peerHigh3Interval peerHigh4Window (by decide +kernel)
theorem peerHigh4Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh4U :=
  intervalExcluded_join _ peerHigh3U _ _ (peerHigh3Joined h) peerHigh4Window (by decide +kernel)
#print axioms peerHigh4PrimeQ
#print axioms peerHigh4Window
#print axioms peerHigh4Interval
#print axioms peerHigh4Joined
end Erdos287
