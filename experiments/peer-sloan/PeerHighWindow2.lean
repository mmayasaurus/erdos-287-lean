import PeerHighWindow1
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh2P : Nat := 44352354449591
def peerHigh2H : Nat := peerHigh2P^375
def peerHigh2N : Nat := 2*peerHigh2H
def peerHigh2Q : Nat := peerHigh2N+1
def peerHigh2U : Nat := 13590*(peerHigh2N/5000)
private theorem peerHigh2BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh2BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh2BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh2BasePrime229 : Nat.Prime 229 := by norm_num
private theorem peerHigh2BasePrime239 : Nat.Prime 239 := by norm_num
private theorem peerHigh2BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh2BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh2BasePrime6673 : Nat.Prime 6673 := by norm_num
private theorem peerHigh2BasePrime1227833 : Nat.Prime 1227833 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(23,1),(6673,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh2BasePrime2 | exact peerHigh2BasePrime23 | exact peerHigh2BasePrime6673
  · decide +kernel
private theorem peerHigh2BasePrime7366999 : Nat.Prime 7366999 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,1),(3,1),(1227833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh2BasePrime2 | exact peerHigh2BasePrime3 | exact peerHigh2BasePrime1227833
  · decide +kernel
private theorem peerHigh2BasePrime44352354449591 : Nat.Prime 44352354449591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(11,1),(229,1),(239,1),(7366999,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh2BasePrime2 | exact peerHigh2BasePrime5 | exact peerHigh2BasePrime11 | exact peerHigh2BasePrime229 | exact peerHigh2BasePrime239 | exact peerHigh2BasePrime7366999
  · decide +kernel
theorem peerHigh2PrimeP : peerHigh2P.Prime := peerHigh2BasePrime44352354449591
theorem peerHigh2PrimeQ : peerHigh2Q.Prime :=
  prime_power_pocklington_fast peerHigh2P 375 peerHigh2Q 2 peerHigh2PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh2Window : intervalExcluded (peerHigh2N+1) peerHigh2U :=
  prime_power_adjacent_window peerHigh2P 374 peerHigh2Q peerHigh2N peerHigh2U 5 2
    peerHigh2PrimeP peerHigh2PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh2Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh2U :=
  intervalExcluded_join _ peerHigh1U _ _ peerHigh1Interval peerHigh2Window (by decide +kernel)
theorem peerHigh2Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh2U :=
  intervalExcluded_join _ peerHigh1U _ _ (peerHigh1Joined h) peerHigh2Window (by decide +kernel)
#print axioms peerHigh2PrimeQ
#print axioms peerHigh2Window
#print axioms peerHigh2Interval
#print axioms peerHigh2Joined
end Erdos287
