import PeerHighWindow39
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh40P : Nat := 13367222656826906467
def peerHigh40H : Nat := peerHigh40P^268
def peerHigh40N : Nat := 12*peerHigh40H
def peerHigh40Q : Nat := peerHigh40N+1
def peerHigh40U : Nat := 13590*(peerHigh40N/5000)
private theorem peerHigh40BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh40BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh40BasePrime61 : Nat.Prime 61 := by norm_num
private theorem peerHigh40BasePrime191 : Nat.Prime 191 := by norm_num
private theorem peerHigh40BasePrime409 : Nat.Prime 409 := by norm_num
private theorem peerHigh40BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh40BasePrime1223 : Nat.Prime 1223 := by norm_num
private theorem peerHigh40BasePrime2341 : Nat.Prime 2341 := by norm_num
private theorem peerHigh40BasePrime160330409 : Nat.Prime 160330409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(7,1),(1223,1),(2341,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh40BasePrime2 | exact peerHigh40BasePrime7 | exact peerHigh40BasePrime1223 | exact peerHigh40BasePrime2341
  · decide +kernel
private theorem peerHigh40BasePrime320660819 : Nat.Prime 320660819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(160330409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh40BasePrime2 | exact peerHigh40BasePrime160330409
  · decide +kernel
private theorem peerHigh40BasePrime17315684227 : Nat.Prime 17315684227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(320660819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh40BasePrime2 | exact peerHigh40BasePrime3 | exact peerHigh40BasePrime320660819
  · decide +kernel
private theorem peerHigh40BasePrime13367222656826906467 : Nat.Prime 13367222656826906467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(61,1),(191,1),(409,1),(17315684227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh40BasePrime2 | exact peerHigh40BasePrime3 | exact peerHigh40BasePrime61 | exact peerHigh40BasePrime191 | exact peerHigh40BasePrime409 | exact peerHigh40BasePrime17315684227
  · decide +kernel
theorem peerHigh40PrimeP : peerHigh40P.Prime := peerHigh40BasePrime13367222656826906467
theorem peerHigh40PrimeQ : peerHigh40Q.Prime :=
  prime_power_pocklington_fast peerHigh40P 268 peerHigh40Q 2 peerHigh40PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh40Window : intervalExcluded (peerHigh40N+1) peerHigh40U :=
  prime_power_adjacent_window peerHigh40P 267 peerHigh40Q peerHigh40N peerHigh40U 32 2
    peerHigh40PrimeP peerHigh40PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh40Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh40U :=
  intervalExcluded_join _ peerHigh39U _ _ peerHigh39Interval peerHigh40Window (by decide +kernel)
theorem peerHigh40Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh40U :=
  intervalExcluded_join _ peerHigh39U _ _ (peerHigh39Joined h) peerHigh40Window (by decide +kernel)
#print axioms peerHigh40PrimeQ
#print axioms peerHigh40Window
#print axioms peerHigh40Interval
#print axioms peerHigh40Joined
end Erdos287
