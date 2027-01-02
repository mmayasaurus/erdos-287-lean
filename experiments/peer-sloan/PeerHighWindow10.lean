import PeerHighWindow9
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh10P : Nat := 115740985594363
def peerHigh10H : Nat := peerHigh10P^364
def peerHigh10N : Nat := 6*peerHigh10H
def peerHigh10Q : Nat := peerHigh10N+1
def peerHigh10U : Nat := 13590*(peerHigh10N/5000)
private theorem peerHigh10BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh10BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh10BasePrime6427 : Nat.Prime 6427 := by norm_num
private theorem peerHigh10BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh10BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh10BasePrime257 : Nat.Prime 257 := by norm_num
private theorem peerHigh10BasePrime3539 : Nat.Prime 3539 := by norm_num
private theorem peerHigh10BasePrime3001425901 : Nat.Prime 3001425901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,2),(3,1),(5,2),(11,1),(257,1),(3539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh10BasePrime2 | exact peerHigh10BasePrime3 | exact peerHigh10BasePrime5 | exact peerHigh10BasePrime11 | exact peerHigh10BasePrime257 | exact peerHigh10BasePrime3539
  · decide +kernel
private theorem peerHigh10BasePrime115740985594363 : Nat.Prime 115740985594363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(6427,1),(3001425901,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh10BasePrime2 | exact peerHigh10BasePrime3 | exact peerHigh10BasePrime6427 | exact peerHigh10BasePrime3001425901
  · decide +kernel
theorem peerHigh10PrimeP : peerHigh10P.Prime := peerHigh10BasePrime115740985594363
theorem peerHigh10PrimeQ : peerHigh10Q.Prime :=
  prime_power_pocklington_fast peerHigh10P 364 peerHigh10Q 2 peerHigh10PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh10Window : intervalExcluded (peerHigh10N+1) peerHigh10U :=
  prime_power_adjacent_window peerHigh10P 363 peerHigh10Q peerHigh10N peerHigh10U 16 2
    peerHigh10PrimeP peerHigh10PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh10Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh10U :=
  intervalExcluded_join _ peerHigh9U _ _ peerHigh9Interval peerHigh10Window (by decide +kernel)
theorem peerHigh10Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh10U :=
  intervalExcluded_join _ peerHigh9U _ _ (peerHigh9Joined h) peerHigh10Window (by decide +kernel)
#print axioms peerHigh10PrimeQ
#print axioms peerHigh10Window
#print axioms peerHigh10Interval
#print axioms peerHigh10Joined
end Erdos287
