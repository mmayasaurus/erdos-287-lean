import PeerHighWindow26
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh27P : Nat := 3920153
def peerHigh27H : Nat := peerHigh27P^777
def peerHigh27N : Nat := 6*peerHigh27H
def peerHigh27Q : Nat := peerHigh27N+1
def peerHigh27U : Nat := 13590*(peerHigh27N/5000)
private theorem peerHigh27BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh27BasePrime490019 : Nat.Prime 490019 := by norm_num
private theorem peerHigh27BasePrime3920153 : Nat.Prime 3920153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(490019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh27BasePrime2 | exact peerHigh27BasePrime490019
  · decide +kernel
theorem peerHigh27PrimeP : peerHigh27P.Prime := peerHigh27BasePrime3920153
theorem peerHigh27PrimeQ : peerHigh27Q.Prime :=
  prime_power_pocklington_fast peerHigh27P 777 peerHigh27Q 2 peerHigh27PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh27Window : intervalExcluded (peerHigh27N+1) peerHigh27U :=
  prime_power_adjacent_window peerHigh27P 776 peerHigh27Q peerHigh27N peerHigh27U 16 2
    peerHigh27PrimeP peerHigh27PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh27Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh27U :=
  intervalExcluded_join _ peerHigh26U _ _ peerHigh26Interval peerHigh27Window (by decide +kernel)
theorem peerHigh27Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh27U :=
  intervalExcluded_join _ peerHigh26U _ _ (peerHigh26Joined h) peerHigh27Window (by decide +kernel)
#print axioms peerHigh27PrimeQ
#print axioms peerHigh27Window
#print axioms peerHigh27Interval
#print axioms peerHigh27Joined
end Erdos287
