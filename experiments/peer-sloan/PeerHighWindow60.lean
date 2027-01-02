import PeerHighWindow59
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh60P : Nat := 399591440414982430651
def peerHigh60H : Nat := peerHigh60P^249
def peerHigh60N : Nat := 10*peerHigh60H
def peerHigh60Q : Nat := peerHigh60N+1
def peerHigh60U : Nat := 13590*(peerHigh60N/5000)
private theorem peerHigh60BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh60BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh60BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh60BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh60BasePrime1163 : Nat.Prime 1163 := by norm_num
private theorem peerHigh60BasePrime34807 : Nat.Prime 34807 := by norm_num
private theorem peerHigh60BasePrime485766493 : Nat.Prime 485766493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(1163,1),(34807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh60BasePrime2 | exact peerHigh60BasePrime3 | exact peerHigh60BasePrime1163 | exact peerHigh60BasePrime34807
  · decide +kernel
private theorem peerHigh60BasePrime197 : Nat.Prime 197 := by norm_num
private theorem peerHigh60BasePrime220933 : Nat.Prime 220933 := by norm_num
private theorem peerHigh60BasePrime261142807 : Nat.Prime 261142807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(197,1),(220933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh60BasePrime2 | exact peerHigh60BasePrime3 | exact peerHigh60BasePrime197 | exact peerHigh60BasePrime220933
  · decide +kernel
private theorem peerHigh60BasePrime399591440414982430651 : Nat.Prime 399591440414982430651 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(5,2),(7,1),(485766493,1),(261142807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh60BasePrime2 | exact peerHigh60BasePrime3 | exact peerHigh60BasePrime5 | exact peerHigh60BasePrime7 | exact peerHigh60BasePrime485766493 | exact peerHigh60BasePrime261142807
  · decide +kernel
theorem peerHigh60PrimeP : peerHigh60P.Prime := peerHigh60BasePrime399591440414982430651
theorem peerHigh60PrimeQ : peerHigh60Q.Prime :=
  prime_power_pocklington_fast peerHigh60P 249 peerHigh60Q 2 peerHigh60PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh60Window : intervalExcluded (peerHigh60N+1) peerHigh60U :=
  prime_power_adjacent_window peerHigh60P 248 peerHigh60Q peerHigh60N peerHigh60U 27 2
    peerHigh60PrimeP peerHigh60PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh60Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh60U :=
  intervalExcluded_join _ peerHigh59U _ _ peerHigh59Interval peerHigh60Window (by decide +kernel)
theorem peerHigh60Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh60U :=
  intervalExcluded_join _ peerHigh59U _ _ (peerHigh59Joined h) peerHigh60Window (by decide +kernel)
#print axioms peerHigh60PrimeQ
#print axioms peerHigh60Window
#print axioms peerHigh60Interval
#print axioms peerHigh60Joined
end Erdos287
