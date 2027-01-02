import PeerHighWindow33
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh34P : Nat := 574979711
def peerHigh34H : Nat := peerHigh34P^585
def peerHigh34N : Nat := 6*peerHigh34H
def peerHigh34Q : Nat := peerHigh34N+1
def peerHigh34U : Nat := 13590*(peerHigh34N/5000)
private theorem peerHigh34BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh34BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh34BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh34BasePrime797 : Nat.Prime 797 := by norm_num
private theorem peerHigh34BasePrime3797 : Nat.Prime 3797 := by norm_num
private theorem peerHigh34BasePrime574979711 : Nat.Prime 574979711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(19,1),(797,1),(3797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh34BasePrime2 | exact peerHigh34BasePrime5 | exact peerHigh34BasePrime19 | exact peerHigh34BasePrime797 | exact peerHigh34BasePrime3797
  · decide +kernel
theorem peerHigh34PrimeP : peerHigh34P.Prime := peerHigh34BasePrime574979711
theorem peerHigh34PrimeQ : peerHigh34Q.Prime :=
  prime_power_pocklington_fast peerHigh34P 585 peerHigh34Q 2 peerHigh34PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh34Window : intervalExcluded (peerHigh34N+1) peerHigh34U :=
  prime_power_adjacent_window peerHigh34P 584 peerHigh34Q peerHigh34N peerHigh34U 16 2
    peerHigh34PrimeP peerHigh34PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh34Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh34U :=
  intervalExcluded_join _ peerHigh33U _ _ peerHigh33Interval peerHigh34Window (by decide +kernel)
theorem peerHigh34Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh34U :=
  intervalExcluded_join _ peerHigh33U _ _ (peerHigh33Joined h) peerHigh34Window (by decide +kernel)
#print axioms peerHigh34PrimeQ
#print axioms peerHigh34Window
#print axioms peerHigh34Interval
#print axioms peerHigh34Joined
end Erdos287
