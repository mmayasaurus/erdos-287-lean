import PeerHighWindow46
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh47P : Nat := 1764470021048431219
def peerHigh47H : Nat := peerHigh47P^281
def peerHigh47N : Nat := 12*peerHigh47H
def peerHigh47Q : Nat := peerHigh47N+1
def peerHigh47U : Nat := 13590*(peerHigh47N/5000)
private theorem peerHigh47BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh47BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh47BasePrime375841 : Nat.Prime 375841 := by norm_num
private theorem peerHigh47BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh47BasePrime6577 : Nat.Prime 6577 := by norm_num
private theorem peerHigh47BasePrime495701 : Nat.Prime 495701 := by norm_num
private theorem peerHigh47BasePrime260818038161 : Nat.Prime 260818038161 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(6577,1),(495701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh47BasePrime2 | exact peerHigh47BasePrime5 | exact peerHigh47BasePrime6577 | exact peerHigh47BasePrime495701
  · decide +kernel
private theorem peerHigh47BasePrime1764470021048431219 : Nat.Prime 1764470021048431219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(375841,1),(260818038161,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh47BasePrime2 | exact peerHigh47BasePrime3 | exact peerHigh47BasePrime375841 | exact peerHigh47BasePrime260818038161
  · decide +kernel
theorem peerHigh47PrimeP : peerHigh47P.Prime := peerHigh47BasePrime1764470021048431219
theorem peerHigh47PrimeQ : peerHigh47Q.Prime :=
  prime_power_pocklington_fast peerHigh47P 281 peerHigh47Q 2 peerHigh47PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh47Window : intervalExcluded (peerHigh47N+1) peerHigh47U :=
  prime_power_adjacent_window peerHigh47P 280 peerHigh47Q peerHigh47N peerHigh47U 32 2
    peerHigh47PrimeP peerHigh47PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh47Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh47U :=
  intervalExcluded_join _ peerHigh46U _ _ peerHigh46Interval peerHigh47Window (by decide +kernel)
theorem peerHigh47Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh47U :=
  intervalExcluded_join _ peerHigh46U _ _ (peerHigh46Joined h) peerHigh47Window (by decide +kernel)
#print axioms peerHigh47PrimeQ
#print axioms peerHigh47Window
#print axioms peerHigh47Interval
#print axioms peerHigh47Joined
end Erdos287
