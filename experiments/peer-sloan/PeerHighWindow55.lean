import PeerHighWindow54
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh55P : Nat := 162191297723849123
def peerHigh55H : Nat := peerHigh55P^298
def peerHigh55N : Nat := 12*peerHigh55H
def peerHigh55Q : Nat := peerHigh55N+1
def peerHigh55U : Nat := 13590*(peerHigh55N/5000)
private theorem peerHigh55BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh55BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh55BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh55BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh55BasePrime821 : Nat.Prime 821 := by norm_num
private theorem peerHigh55BasePrime2839019 : Nat.Prime 2839019 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(13,1),(19,1),(821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh55BasePrime2 | exact peerHigh55BasePrime7 | exact peerHigh55BasePrime13 | exact peerHigh55BasePrime19 | exact peerHigh55BasePrime821
  · decide +kernel
private theorem peerHigh55BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh55BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh55BasePrime641 : Nat.Prime 641 := by norm_num
private theorem peerHigh55BasePrime4019 : Nat.Prime 4019 := by norm_num
private theorem peerHigh55BasePrime432798073 : Nat.Prime 432798073 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(7,1),(641,1),(4019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh55BasePrime2 | exact peerHigh55BasePrime3 | exact peerHigh55BasePrime7 | exact peerHigh55BasePrime641 | exact peerHigh55BasePrime4019
  · decide +kernel
private theorem peerHigh55BasePrime28564672819 : Nat.Prime 28564672819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(432798073,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh55BasePrime2 | exact peerHigh55BasePrime3 | exact peerHigh55BasePrime11 | exact peerHigh55BasePrime432798073
  · decide +kernel
private theorem peerHigh55BasePrime162191297723849123 : Nat.Prime 162191297723849123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(2839019,1),(28564672819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh55BasePrime2 | exact peerHigh55BasePrime2839019 | exact peerHigh55BasePrime28564672819
  · decide +kernel
theorem peerHigh55PrimeP : peerHigh55P.Prime := peerHigh55BasePrime162191297723849123
theorem peerHigh55PrimeQ : peerHigh55Q.Prime :=
  prime_power_pocklington_fast peerHigh55P 298 peerHigh55Q 2 peerHigh55PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh55Window : intervalExcluded (peerHigh55N+1) peerHigh55U :=
  prime_power_adjacent_window peerHigh55P 297 peerHigh55Q peerHigh55N peerHigh55U 32 2
    peerHigh55PrimeP peerHigh55PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh55Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh55U :=
  intervalExcluded_join _ peerHigh54U _ _ peerHigh54Interval peerHigh55Window (by decide +kernel)
theorem peerHigh55Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh55U :=
  intervalExcluded_join _ peerHigh54U _ _ (peerHigh54Joined h) peerHigh55Window (by decide +kernel)
#print axioms peerHigh55PrimeQ
#print axioms peerHigh55Window
#print axioms peerHigh55Interval
#print axioms peerHigh55Joined
end Erdos287
