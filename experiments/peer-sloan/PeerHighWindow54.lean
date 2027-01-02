import PeerHighWindow53
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh54P : Nat := 4516670684481539803044941
def peerHigh54H : Nat := peerHigh54P^208
def peerHigh54N : Nat := 20*peerHigh54H
def peerHigh54Q : Nat := peerHigh54N-1
def peerHigh54U : Nat := 13590*(peerHigh54Q/5000)
private theorem peerHigh54BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh54BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh54BasePrime983 : Nat.Prime 983 := by norm_num
private theorem peerHigh54BasePrime1483 : Nat.Prime 1483 := by norm_num
private theorem peerHigh54BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh54BasePrime25189 : Nat.Prime 25189 := by norm_num
private theorem peerHigh54BasePrime107 : Nat.Prime 107 := by norm_num
private theorem peerHigh54BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh54BasePrime158393 : Nat.Prime 158393 := by norm_num
private theorem peerHigh54BasePrime13305013 : Nat.Prime 13305013 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(158393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh54BasePrime2 | exact peerHigh54BasePrime3 | exact peerHigh54BasePrime7 | exact peerHigh54BasePrime158393
  · decide +kernel
private theorem peerHigh54BasePrime53220053 : Nat.Prime 53220053 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13305013,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh54BasePrime2 | exact peerHigh54BasePrime13305013
  · decide +kernel
private theorem peerHigh54BasePrime341672740261 : Nat.Prime 341672740261 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(107,1),(53220053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh54BasePrime2 | exact peerHigh54BasePrime3 | exact peerHigh54BasePrime5 | exact peerHigh54BasePrime107 | exact peerHigh54BasePrime53220053
  · decide +kernel
private theorem peerHigh54BasePrime154915103779817923 : Nat.Prime 154915103779817923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(25189,1),(341672740261,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh54BasePrime2 | exact peerHigh54BasePrime3 | exact peerHigh54BasePrime25189 | exact peerHigh54BasePrime341672740261
  · decide +kernel
private theorem peerHigh54BasePrime4516670684481539803044941 : Nat.Prime 4516670684481539803044941 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(983,1),(1483,1),(154915103779817923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh54BasePrime2 | exact peerHigh54BasePrime5 | exact peerHigh54BasePrime983 | exact peerHigh54BasePrime1483 | exact peerHigh54BasePrime154915103779817923
  · decide +kernel
theorem peerHigh54PrimeP : peerHigh54P.Prime := peerHigh54BasePrime4516670684481539803044941
theorem peerHigh54PrimeQ : peerHigh54Q.Prime :=
  companion_pair_pocklington peerHigh54P 208 peerHigh54Q peerHigh54N 4 17041 peerHigh54PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh54Window : intervalExcluded (peerHigh54Q+1) peerHigh54U :=
  prime_power_adjacent_window_both peerHigh54Q 0 peerHigh54P 207 peerHigh54Q peerHigh54U 2 54
    peerHigh54PrimeQ peerHigh54PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh54Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh54U :=
  intervalExcluded_join _ peerHigh53U _ _ peerHigh53Interval peerHigh54Window (by decide +kernel)
theorem peerHigh54Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh54U :=
  intervalExcluded_join _ peerHigh53U _ _ (peerHigh53Joined h) peerHigh54Window (by decide +kernel)
#print axioms peerHigh54PrimeQ
#print axioms peerHigh54Window
#print axioms peerHigh54Interval
#print axioms peerHigh54Joined
end Erdos287
