import PeerHighWindow27
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh28P : Nat := 3778548509
def peerHigh28H : Nat := peerHigh28P^535
def peerHigh28N : Nat := 2*peerHigh28H
def peerHigh28Q : Nat := peerHigh28N+1
def peerHigh28U : Nat := 13590*(peerHigh28N/5000)
private theorem peerHigh28BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh28BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh28BasePrime439 : Nat.Prime 439 := by norm_num
private theorem peerHigh28BasePrime307399 : Nat.Prime 307399 := by norm_num
private theorem peerHigh28BasePrime3778548509 : Nat.Prime 3778548509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(439,1),(307399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh28BasePrime2 | exact peerHigh28BasePrime7 | exact peerHigh28BasePrime439 | exact peerHigh28BasePrime307399
  · decide +kernel
theorem peerHigh28PrimeP : peerHigh28P.Prime := peerHigh28BasePrime3778548509
theorem peerHigh28PrimeQ : peerHigh28Q.Prime :=
  prime_power_pocklington_fast peerHigh28P 535 peerHigh28Q 2 peerHigh28PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh28Window : intervalExcluded (peerHigh28N+1) peerHigh28U :=
  prime_power_adjacent_window peerHigh28P 534 peerHigh28Q peerHigh28N peerHigh28U 5 2
    peerHigh28PrimeP peerHigh28PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh28Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh28U :=
  intervalExcluded_join _ peerHigh27U _ _ peerHigh27Interval peerHigh28Window (by decide +kernel)
theorem peerHigh28Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh28U :=
  intervalExcluded_join _ peerHigh27U _ _ (peerHigh27Joined h) peerHigh28Window (by decide +kernel)
#print axioms peerHigh28PrimeQ
#print axioms peerHigh28Window
#print axioms peerHigh28Interval
#print axioms peerHigh28Joined
end Erdos287
