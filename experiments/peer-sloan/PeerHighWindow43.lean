import PeerHighWindow42
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh43P : Nat := 10344273919317532781223102211
def peerHigh43H : Nat := peerHigh43P^183
def peerHigh43N : Nat := 14*peerHigh43H
def peerHigh43Q : Nat := peerHigh43N-1
def peerHigh43U : Nat := 13590*(peerHigh43Q/5000)
private theorem peerHigh43BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh43BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh43BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh43BasePrime847991 : Nat.Prime 847991 := by norm_num
private theorem peerHigh43BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh43BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh43BasePrime857 : Nat.Prime 857 := by norm_num
private theorem peerHigh43BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh43BasePrime359 : Nat.Prime 359 := by norm_num
private theorem peerHigh43BasePrime1453 : Nat.Prime 1453 := by norm_num
private theorem peerHigh43BasePrime4507 : Nat.Prime 4507 := by norm_num
private theorem peerHigh43BasePrime12601 : Nat.Prime 12601 := by norm_num
private theorem peerHigh43BasePrime414744531240047 : Nat.Prime 414744531240047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(359,1),(1453,1),(4507,1),(12601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh43BasePrime2 | exact peerHigh43BasePrime7 | exact peerHigh43BasePrime359 | exact peerHigh43BasePrime1453 | exact peerHigh43BasePrime4507 | exact peerHigh43BasePrime12601
  · decide +kernel
private theorem peerHigh43BasePrime406618856383991999177 : Nat.Prime 406618856383991999177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(13,1),(857,1),(414744531240047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh43BasePrime2 | exact peerHigh43BasePrime11 | exact peerHigh43BasePrime13 | exact peerHigh43BasePrime857 | exact peerHigh43BasePrime414744531240047
  · decide +kernel
private theorem peerHigh43BasePrime10344273919317532781223102211 : Nat.Prime 10344273919317532781223102211 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(847991,1),(406618856383991999177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh43BasePrime2 | exact peerHigh43BasePrime3 | exact peerHigh43BasePrime5 | exact peerHigh43BasePrime847991 | exact peerHigh43BasePrime406618856383991999177
  · decide +kernel
theorem peerHigh43PrimeP : peerHigh43P.Prime := peerHigh43BasePrime10344273919317532781223102211
theorem peerHigh43PrimeQ : peerHigh43Q.Prime :=
  companion_pair_pocklington peerHigh43P 183 peerHigh43Q peerHigh43N 3 17036 peerHigh43PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh43Window : intervalExcluded (peerHigh43Q+1) peerHigh43U :=
  prime_power_adjacent_window_both peerHigh43Q 0 peerHigh43P 182 peerHigh43Q peerHigh43U 2 38
    peerHigh43PrimeQ peerHigh43PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh43Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh43U :=
  intervalExcluded_join _ peerHigh42U _ _ peerHigh42Interval peerHigh43Window (by decide +kernel)
theorem peerHigh43Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh43U :=
  intervalExcluded_join _ peerHigh42U _ _ (peerHigh42Joined h) peerHigh43Window (by decide +kernel)
#print axioms peerHigh43PrimeQ
#print axioms peerHigh43Window
#print axioms peerHigh43Interval
#print axioms peerHigh43Joined
end Erdos287
