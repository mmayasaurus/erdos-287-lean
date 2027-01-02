import PeerHighWindow20
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh21P : Nat := 87437951
def peerHigh21H : Nat := peerHigh21P^645
def peerHigh21N : Nat := 2*peerHigh21H
def peerHigh21Q : Nat := peerHigh21N+1
def peerHigh21U : Nat := 13590*(peerHigh21N/5000)
private theorem peerHigh21BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh21BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh21BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh21BasePrime139 : Nat.Prime 139 := by norm_num
private theorem peerHigh21BasePrime547 : Nat.Prime 547 := by norm_num
private theorem peerHigh21BasePrime87437951 : Nat.Prime 87437951 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,1),(5,2),(23,1),(139,1),(547,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh21BasePrime2 | exact peerHigh21BasePrime5 | exact peerHigh21BasePrime23 | exact peerHigh21BasePrime139 | exact peerHigh21BasePrime547
  · decide +kernel
theorem peerHigh21PrimeP : peerHigh21P.Prime := peerHigh21BasePrime87437951
theorem peerHigh21PrimeQ : peerHigh21Q.Prime :=
  prime_power_pocklington_fast peerHigh21P 645 peerHigh21Q 2 peerHigh21PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh21Window : intervalExcluded (peerHigh21N+1) peerHigh21U :=
  prime_power_adjacent_window peerHigh21P 644 peerHigh21Q peerHigh21N peerHigh21U 5 2
    peerHigh21PrimeP peerHigh21PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh21Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh21U :=
  intervalExcluded_join _ peerHigh20U _ _ peerHigh20Interval peerHigh21Window (by decide +kernel)
theorem peerHigh21Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh21U :=
  intervalExcluded_join _ peerHigh20U _ _ (peerHigh20Joined h) peerHigh21Window (by decide +kernel)
#print axioms peerHigh21PrimeQ
#print axioms peerHigh21Window
#print axioms peerHigh21Interval
#print axioms peerHigh21Joined
end Erdos287
