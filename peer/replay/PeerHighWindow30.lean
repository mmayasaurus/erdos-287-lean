import PeerHighWindow29
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh30P : Nat := 4424887
def peerHigh30H : Nat := peerHigh30P^771
def peerHigh30N : Nat := 4*peerHigh30H
def peerHigh30Q : Nat := peerHigh30N+1
def peerHigh30U : Nat := 13590*(peerHigh30N/5000)
private theorem peerHigh30BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh30BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh30BasePrime293 : Nat.Prime 293 := by norm_num
private theorem peerHigh30BasePrime839 : Nat.Prime 839 := by norm_num
private theorem peerHigh30BasePrime4424887 : Nat.Prime 4424887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(293,1),(839,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh30BasePrime2 | exact peerHigh30BasePrime3 | exact peerHigh30BasePrime293 | exact peerHigh30BasePrime839
  · decide +kernel
theorem peerHigh30PrimeP : peerHigh30P.Prime := peerHigh30BasePrime4424887
theorem peerHigh30PrimeQ : peerHigh30Q.Prime :=
  prime_power_pocklington_fast peerHigh30P 771 peerHigh30Q 2 peerHigh30PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh30Window : intervalExcluded (peerHigh30N+1) peerHigh30U :=
  prime_power_adjacent_window peerHigh30P 770 peerHigh30Q peerHigh30N peerHigh30U 10 2
    peerHigh30PrimeP peerHigh30PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh30Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh30U :=
  intervalExcluded_join _ peerHigh29U _ _ peerHigh29Interval peerHigh30Window (by decide +kernel)
theorem peerHigh30Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh30U :=
  intervalExcluded_join _ peerHigh29U _ _ (peerHigh29Joined h) peerHigh30Window (by decide +kernel)
#print axioms peerHigh30PrimeQ
#print axioms peerHigh30Window
#print axioms peerHigh30Interval
#print axioms peerHigh30Joined
end Erdos287
