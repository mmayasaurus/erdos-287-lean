import WandyJoin
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh1P : Nat := 14575373933795541091
def peerHigh1H : Nat := peerHigh1P^267
def peerHigh1N : Nat := 10*peerHigh1H
def peerHigh1Q : Nat := peerHigh1N+1
def peerHigh1U : Nat := 13590*(peerHigh1N/5000)
private theorem peerHigh1BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh1BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh1BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh1BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh1BasePrime54469 : Nat.Prime 54469 := by norm_num
private theorem peerHigh1BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh1BasePrime467 : Nat.Prime 467 := by norm_num
private theorem peerHigh1BasePrime14071 : Nat.Prime 14071 := by norm_num
private theorem peerHigh1BasePrime5243783287 : Nat.Prime 5243783287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(7,1),(19,1),(467,1),(14071,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh1BasePrime2 | exact peerHigh1BasePrime3 | exact peerHigh1BasePrime7 | exact peerHigh1BasePrime19 | exact peerHigh1BasePrime467 | exact peerHigh1BasePrime14071
  · decide +kernel
private theorem peerHigh1BasePrime14575373933795541091 : Nat.Prime 14575373933795541091 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,6),(5,1),(7,1),(54469,1),(5243783287,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh1BasePrime2 | exact peerHigh1BasePrime3 | exact peerHigh1BasePrime5 | exact peerHigh1BasePrime7 | exact peerHigh1BasePrime54469 | exact peerHigh1BasePrime5243783287
  · decide +kernel
theorem peerHigh1PrimeP : peerHigh1P.Prime := peerHigh1BasePrime14575373933795541091
theorem peerHigh1PrimeQ : peerHigh1Q.Prime :=
  prime_power_pocklington_fast peerHigh1P 267 peerHigh1Q 2 peerHigh1PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh1Window : intervalExcluded (peerHigh1N+1) peerHigh1U :=
  prime_power_adjacent_window peerHigh1P 266 peerHigh1Q peerHigh1N peerHigh1U 27 2
    peerHigh1PrimeP peerHigh1PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh1Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh1U :=
  intervalExcluded_join _ (5^24*2^16945) _ _ wandy_interval peerHigh1Window (by decide +kernel)
theorem peerHigh1Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh1U :=
  intervalExcluded_join _ (5^24*2^16945) _ _ (wandy_joined_from_sloan h) peerHigh1Window (by decide +kernel)
#print axioms peerHigh1PrimeQ
#print axioms peerHigh1Window
#print axioms peerHigh1Interval
#print axioms peerHigh1Joined
end Erdos287
