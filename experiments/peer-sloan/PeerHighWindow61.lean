import PeerHighWindow60
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh61P : Nat := 937565857074731679832019
def peerHigh61H : Nat := peerHigh61P^214
def peerHigh61N : Nat := 10*peerHigh61H
def peerHigh61Q : Nat := peerHigh61N+1
def peerHigh61U : Nat := 13590*(peerHigh61N/5000)
private theorem peerHigh61BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh61BasePrime563 : Nat.Prime 563 := by norm_num
private theorem peerHigh61BasePrime1193 : Nat.Prime 1193 := by norm_num
private theorem peerHigh61BasePrime1877 : Nat.Prime 1877 := by norm_num
private theorem peerHigh61BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh61BasePrime60811 : Nat.Prime 60811 := by norm_num
private theorem peerHigh61BasePrime1702709 : Nat.Prime 1702709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(60811,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh61BasePrime2 | exact peerHigh61BasePrime7 | exact peerHigh61BasePrime60811
  · decide +kernel
private theorem peerHigh61BasePrime991 : Nat.Prime 991 := by norm_num
private theorem peerHigh61BasePrime110183 : Nat.Prime 110183 := by norm_num
private theorem peerHigh61BasePrime218382707 : Nat.Prime 218382707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(991,1),(110183,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh61BasePrime2 | exact peerHigh61BasePrime991 | exact peerHigh61BasePrime110183
  · decide +kernel
private theorem peerHigh61BasePrime937565857074731679832019 : Nat.Prime 937565857074731679832019 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(563,1),(1193,1),(1877,1),(1702709,1),(218382707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh61BasePrime2 | exact peerHigh61BasePrime563 | exact peerHigh61BasePrime1193 | exact peerHigh61BasePrime1877 | exact peerHigh61BasePrime1702709 | exact peerHigh61BasePrime218382707
  · decide +kernel
theorem peerHigh61PrimeP : peerHigh61P.Prime := peerHigh61BasePrime937565857074731679832019
theorem peerHigh61PrimeQ : peerHigh61Q.Prime :=
  prime_power_pocklington_fast peerHigh61P 214 peerHigh61Q 2 peerHigh61PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh61Window : intervalExcluded (peerHigh61N+1) peerHigh61U :=
  prime_power_adjacent_window peerHigh61P 213 peerHigh61Q peerHigh61N peerHigh61U 27 2
    peerHigh61PrimeP peerHigh61PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh61Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh61U :=
  intervalExcluded_join _ peerHigh60U _ _ peerHigh60Interval peerHigh61Window (by decide +kernel)
theorem peerHigh61Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh61U :=
  intervalExcluded_join _ peerHigh60U _ _ (peerHigh60Joined h) peerHigh61Window (by decide +kernel)
#print axioms peerHigh61PrimeQ
#print axioms peerHigh61Window
#print axioms peerHigh61Interval
#print axioms peerHigh61Joined
end Erdos287
