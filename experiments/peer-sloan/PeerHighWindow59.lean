import PeerHighWindow58
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh59P : Nat := 108933579508670133272787749
def peerHigh59H : Nat := peerHigh59P^197
def peerHigh59N : Nat := 12*peerHigh59H
def peerHigh59Q : Nat := peerHigh59N-1
def peerHigh59U : Nat := 13590*(peerHigh59Q/5000)
private theorem peerHigh59BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh59BasePrime691 : Nat.Prime 691 := by norm_num
private theorem peerHigh59BasePrime823 : Nat.Prime 823 := by norm_num
private theorem peerHigh59BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh59BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh59BasePrime6469 : Nat.Prime 6469 := by norm_num
private theorem peerHigh59BasePrime5099 : Nat.Prime 5099 := by norm_num
private theorem peerHigh59BasePrime26718199111 : Nat.Prime 26718199111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(5,1),(6469,1),(5099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh59BasePrime2 | exact peerHigh59BasePrime3 | exact peerHigh59BasePrime5 | exact peerHigh59BasePrime6469 | exact peerHigh59BasePrime5099
  · decide +kernel
private theorem peerHigh59BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh59BasePrime787 : Nat.Prime 787 := by norm_num
private theorem peerHigh59BasePrime5501 : Nat.Prime 5501 := by norm_num
private theorem peerHigh59BasePrime1792324819 : Nat.Prime 1792324819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(23,1),(787,1),(5501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh59BasePrime2 | exact peerHigh59BasePrime3 | exact peerHigh59BasePrime23 | exact peerHigh59BasePrime787 | exact peerHigh59BasePrime5501
  · decide +kernel
private theorem peerHigh59BasePrime108933579508670133272787749 : Nat.Prime 108933579508670133272787749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(691,1),(823,1),(26718199111,1),(1792324819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh59BasePrime2 | exact peerHigh59BasePrime691 | exact peerHigh59BasePrime823 | exact peerHigh59BasePrime26718199111 | exact peerHigh59BasePrime1792324819
  · decide +kernel
theorem peerHigh59PrimeP : peerHigh59P.Prime := peerHigh59BasePrime108933579508670133272787749
theorem peerHigh59PrimeQ : peerHigh59Q.Prime :=
  companion_pair_pocklington peerHigh59P 197 peerHigh59Q peerHigh59N 3 17044 peerHigh59PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh59Window : intervalExcluded (peerHigh59Q+1) peerHigh59U :=
  prime_power_adjacent_window_both peerHigh59Q 0 peerHigh59P 196 peerHigh59Q peerHigh59U 2 32
    peerHigh59PrimeQ peerHigh59PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh59Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh59U :=
  intervalExcluded_join _ peerHigh58U _ _ peerHigh58Interval peerHigh59Window (by decide +kernel)
theorem peerHigh59Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh59U :=
  intervalExcluded_join _ peerHigh58U _ _ (peerHigh58Joined h) peerHigh59Window (by decide +kernel)
#print axioms peerHigh59PrimeQ
#print axioms peerHigh59Window
#print axioms peerHigh59Interval
#print axioms peerHigh59Joined
end Erdos287
