import PeerHighWindow50
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh51P : Nat := 7415323313509288536270957623
def peerHigh51H : Nat := peerHigh51P^184
def peerHigh51N : Nat := 12*peerHigh51H
def peerHigh51Q : Nat := peerHigh51N-1
def peerHigh51U : Nat := 13590*(peerHigh51Q/5000)
private theorem peerHigh51BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh51BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh51BasePrime41 : Nat.Prime 41 := by norm_num
private theorem peerHigh51BasePrime827 : Nat.Prime 827 := by norm_num
private theorem peerHigh51BasePrime1966607 : Nat.Prime 1966607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(29,1),(41,1),(827,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh51BasePrime2 | exact peerHigh51BasePrime29 | exact peerHigh51BasePrime41 | exact peerHigh51BasePrime827
  · decide +kernel
private theorem peerHigh51BasePrime761 : Nat.Prime 761 := by norm_num
private theorem peerHigh51BasePrime59093 : Nat.Prime 59093 := by norm_num
private theorem peerHigh51BasePrime179879093 : Nat.Prime 179879093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(761,1),(59093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh51BasePrime2 | exact peerHigh51BasePrime761 | exact peerHigh51BasePrime59093
  · decide +kernel
private theorem peerHigh51BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh51BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh51BasePrime89 : Nat.Prime 89 := by norm_num
private theorem peerHigh51BasePrime101 : Nat.Prime 101 := by norm_num
private theorem peerHigh51BasePrime260263 : Nat.Prime 260263 := by norm_num
private theorem peerHigh51BasePrime10480978399361 : Nat.Prime 10480978399361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(5,1),(7,1),(89,1),(101,1),(260263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh51BasePrime2 | exact peerHigh51BasePrime5 | exact peerHigh51BasePrime7 | exact peerHigh51BasePrime89 | exact peerHigh51BasePrime101 | exact peerHigh51BasePrime260263
  · decide +kernel
private theorem peerHigh51BasePrime7415323313509288536270957623 : Nat.Prime 7415323313509288536270957623 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1966607,1),(179879093,1),(10480978399361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh51BasePrime2 | exact peerHigh51BasePrime1966607 | exact peerHigh51BasePrime179879093 | exact peerHigh51BasePrime10480978399361
  · decide +kernel
theorem peerHigh51PrimeP : peerHigh51P.Prime := peerHigh51BasePrime7415323313509288536270957623
theorem peerHigh51PrimeQ : peerHigh51Q.Prime :=
  companion_pair_pocklington peerHigh51P 184 peerHigh51Q peerHigh51N 6 17040 peerHigh51PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh51Window : intervalExcluded (peerHigh51Q+1) peerHigh51U :=
  prime_power_adjacent_window_both peerHigh51Q 0 peerHigh51P 183 peerHigh51Q peerHigh51U 2 32
    peerHigh51PrimeQ peerHigh51PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh51Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh51U :=
  intervalExcluded_join _ peerHigh50U _ _ peerHigh50Interval peerHigh51Window (by decide +kernel)
theorem peerHigh51Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh51U :=
  intervalExcluded_join _ peerHigh50U _ _ (peerHigh50Joined h) peerHigh51Window (by decide +kernel)
#print axioms peerHigh51PrimeQ
#print axioms peerHigh51Window
#print axioms peerHigh51Interval
#print axioms peerHigh51Joined
end Erdos287
