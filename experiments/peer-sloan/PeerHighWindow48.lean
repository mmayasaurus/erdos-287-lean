import PeerHighWindow47
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh48P : Nat := 367697227523854646836015991
def peerHigh48H : Nat := peerHigh48P^193
def peerHigh48N : Nat := 18*peerHigh48H
def peerHigh48Q : Nat := peerHigh48N+1
def peerHigh48U : Nat := 13590*(peerHigh48N/5000)
private theorem peerHigh48BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh48BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh48BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh48BasePrime757 : Nat.Prime 757 := by norm_num
private theorem peerHigh48BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh48BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh48BasePrime26053 : Nat.Prime 26053 := by norm_num
private theorem peerHigh48BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh48BasePrime1489 : Nat.Prime 1489 := by norm_num
private theorem peerHigh48BasePrime82493 : Nat.Prime 82493 := by norm_num
private theorem peerHigh48BasePrime48641502493 : Nat.Prime 48641502493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(11,1),(1489,1),(82493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh48BasePrime2 | exact peerHigh48BasePrime3 | exact peerHigh48BasePrime11 | exact peerHigh48BasePrime1489 | exact peerHigh48BasePrime82493
  · decide +kernel
private theorem peerHigh48BasePrime1751094089749 : Nat.Prime 1751094089749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(48641502493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh48BasePrime2 | exact peerHigh48BasePrime3 | exact peerHigh48BasePrime48641502493
  · decide +kernel
private theorem peerHigh48BasePrime6938992782107089013701 : Nat.Prime 6938992782107089013701 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,2),(13,2),(26053,1),(1751094089749,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh48BasePrime2 | exact peerHigh48BasePrime3 | exact peerHigh48BasePrime5 | exact peerHigh48BasePrime13 | exact peerHigh48BasePrime26053 | exact peerHigh48BasePrime1751094089749
  · decide +kernel
private theorem peerHigh48BasePrime367697227523854646836015991 : Nat.Prime 367697227523854646836015991 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(757,1),(6938992782107089013701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh48BasePrime2 | exact peerHigh48BasePrime5 | exact peerHigh48BasePrime7 | exact peerHigh48BasePrime757 | exact peerHigh48BasePrime6938992782107089013701
  · decide +kernel
theorem peerHigh48PrimeP : peerHigh48P.Prime := peerHigh48BasePrime367697227523854646836015991
theorem peerHigh48PrimeQ : peerHigh48Q.Prime :=
  prime_power_pocklington_fast peerHigh48P 193 peerHigh48Q 2 peerHigh48PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh48Window : intervalExcluded (peerHigh48N+1) peerHigh48U :=
  prime_power_adjacent_window peerHigh48P 192 peerHigh48Q peerHigh48N peerHigh48U 48 2
    peerHigh48PrimeP peerHigh48PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh48Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh48U :=
  intervalExcluded_join _ peerHigh47U _ _ peerHigh47Interval peerHigh48Window (by decide +kernel)
theorem peerHigh48Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh48U :=
  intervalExcluded_join _ peerHigh47U _ _ (peerHigh47Joined h) peerHigh48Window (by decide +kernel)
#print axioms peerHigh48PrimeQ
#print axioms peerHigh48Window
#print axioms peerHigh48Interval
#print axioms peerHigh48Joined
end Erdos287
