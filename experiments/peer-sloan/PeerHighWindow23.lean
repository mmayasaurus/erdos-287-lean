import PeerHighWindow22
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh23P : Nat := 9736823
def peerHigh23H : Nat := peerHigh23P^733
def peerHigh23N : Nat := 6*peerHigh23H
def peerHigh23Q : Nat := peerHigh23N+1
def peerHigh23U : Nat := 13590*(peerHigh23N/5000)
private theorem peerHigh23BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh23BasePrime397 : Nat.Prime 397 := by norm_num
private theorem peerHigh23BasePrime12263 : Nat.Prime 12263 := by norm_num
private theorem peerHigh23BasePrime9736823 : Nat.Prime 9736823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(397,1),(12263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh23BasePrime2 | exact peerHigh23BasePrime397 | exact peerHigh23BasePrime12263
  · decide +kernel
theorem peerHigh23PrimeP : peerHigh23P.Prime := peerHigh23BasePrime9736823
theorem peerHigh23PrimeQ : peerHigh23Q.Prime :=
  prime_power_pocklington_fast peerHigh23P 733 peerHigh23Q 2 peerHigh23PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh23Window : intervalExcluded (peerHigh23N+1) peerHigh23U :=
  prime_power_adjacent_window peerHigh23P 732 peerHigh23Q peerHigh23N peerHigh23U 16 2
    peerHigh23PrimeP peerHigh23PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh23Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh23U :=
  intervalExcluded_join _ peerHigh22U _ _ peerHigh22Interval peerHigh23Window (by decide +kernel)
theorem peerHigh23Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh23U :=
  intervalExcluded_join _ peerHigh22U _ _ (peerHigh22Joined h) peerHigh23Window (by decide +kernel)
#print axioms peerHigh23PrimeQ
#print axioms peerHigh23Window
#print axioms peerHigh23Interval
#print axioms peerHigh23Joined
end Erdos287
