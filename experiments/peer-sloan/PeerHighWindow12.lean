import PeerHighWindow11
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh12P : Nat := 11473843131763
def peerHigh12H : Nat := peerHigh12P^392
def peerHigh12N : Nat := 6*peerHigh12H
def peerHigh12Q : Nat := peerHigh12N+1
def peerHigh12U : Nat := 13590*(peerHigh12N/5000)
private theorem peerHigh12BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh12BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh12BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh12BasePrime37 : Nat.Prime 37 := by norm_num
private theorem peerHigh12BasePrime41 : Nat.Prime 41 := by norm_num
private theorem peerHigh12BasePrime641 : Nat.Prime 641 := by norm_num
private theorem peerHigh12BasePrime178781 : Nat.Prime 178781 := by norm_num
private theorem peerHigh12BasePrime11473843131763 : Nat.Prime 11473843131763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(37,1),(41,1),(641,1),(178781,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh12BasePrime2 | exact peerHigh12BasePrime3 | exact peerHigh12BasePrime11 | exact peerHigh12BasePrime37 | exact peerHigh12BasePrime41 | exact peerHigh12BasePrime641 | exact peerHigh12BasePrime178781
  · decide +kernel
theorem peerHigh12PrimeP : peerHigh12P.Prime := peerHigh12BasePrime11473843131763
theorem peerHigh12PrimeQ : peerHigh12Q.Prime :=
  prime_power_pocklington_fast peerHigh12P 392 peerHigh12Q 2 peerHigh12PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh12Window : intervalExcluded (peerHigh12N+1) peerHigh12U :=
  prime_power_adjacent_window peerHigh12P 391 peerHigh12Q peerHigh12N peerHigh12U 16 2
    peerHigh12PrimeP peerHigh12PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh12Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh12U :=
  intervalExcluded_join _ peerHigh11U _ _ peerHigh11Interval peerHigh12Window (by decide +kernel)
theorem peerHigh12Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh12U :=
  intervalExcluded_join _ peerHigh11U _ _ (peerHigh11Joined h) peerHigh12Window (by decide +kernel)
#print axioms peerHigh12PrimeQ
#print axioms peerHigh12Window
#print axioms peerHigh12Interval
#print axioms peerHigh12Joined
end Erdos287
