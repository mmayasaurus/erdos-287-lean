import PeerHighWindow56
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh57P : Nat := 1565911323813398973722083
def peerHigh57H : Nat := peerHigh57P^212
def peerHigh57N : Nat := 12*peerHigh57H
def peerHigh57Q : Nat := peerHigh57N-1
def peerHigh57U : Nat := 13590*(peerHigh57Q/5000)
private theorem peerHigh57BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh57BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh57BasePrime281 : Nat.Prime 281 := by norm_num
private theorem peerHigh57BasePrime19 : Nat.Prime 19 := by norm_num
private theorem peerHigh57BasePrime59 : Nat.Prime 59 := by norm_num
private theorem peerHigh57BasePrime5153 : Nat.Prime 5153 := by norm_num
private theorem peerHigh57BasePrime69318157 : Nat.Prime 69318157 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(19,1),(59,1),(5153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh57BasePrime2 | exact peerHigh57BasePrime3 | exact peerHigh57BasePrime19 | exact peerHigh57BasePrime59 | exact peerHigh57BasePrime5153
  · decide +kernel
private theorem peerHigh57BasePrime223 : Nat.Prime 223 := by norm_num
private theorem peerHigh57BasePrime79 : Nat.Prime 79 := by norm_num
private theorem peerHigh57BasePrime6113 : Nat.Prime 6113 := by norm_num
private theorem peerHigh57BasePrime185443969 : Nat.Prime 185443969 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=22) (factorization:=[(2,7),(3,1),(79,1),(6113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh57BasePrime2 | exact peerHigh57BasePrime3 | exact peerHigh57BasePrime79 | exact peerHigh57BasePrime6113
  · decide +kernel
private theorem peerHigh57BasePrime4466232549397 : Nat.Prime 4466232549397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(223,1),(185443969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh57BasePrime2 | exact peerHigh57BasePrime3 | exact peerHigh57BasePrime223 | exact peerHigh57BasePrime185443969
  · decide +kernel
private theorem peerHigh57BasePrime1565911323813398973722083 : Nat.Prime 1565911323813398973722083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(281,1),(69318157,1),(4466232549397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh57BasePrime2 | exact peerHigh57BasePrime3 | exact peerHigh57BasePrime281 | exact peerHigh57BasePrime69318157 | exact peerHigh57BasePrime4466232549397
  · decide +kernel
theorem peerHigh57PrimeP : peerHigh57P.Prime := peerHigh57BasePrime1565911323813398973722083
theorem peerHigh57PrimeQ : peerHigh57Q.Prime :=
  companion_pair_pocklington peerHigh57P 212 peerHigh57Q peerHigh57N 5 17044 peerHigh57PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh57Window : intervalExcluded (peerHigh57Q+1) peerHigh57U :=
  prime_power_adjacent_window_both peerHigh57Q 0 peerHigh57P 211 peerHigh57Q peerHigh57U 2 32
    peerHigh57PrimeQ peerHigh57PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh57Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh57U :=
  intervalExcluded_join _ peerHigh56U _ _ peerHigh56Interval peerHigh57Window (by decide +kernel)
theorem peerHigh57Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh57U :=
  intervalExcluded_join _ peerHigh56U _ _ (peerHigh56Joined h) peerHigh57Window (by decide +kernel)
#print axioms peerHigh57PrimeQ
#print axioms peerHigh57Window
#print axioms peerHigh57Interval
#print axioms peerHigh57Joined
end Erdos287
