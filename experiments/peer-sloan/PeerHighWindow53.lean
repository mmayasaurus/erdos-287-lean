import PeerHighWindow52
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh53P : Nat := 393797696314549491247
def peerHigh53H : Nat := peerHigh53P^249
def peerHigh53N : Nat := 14*peerHigh53H
def peerHigh53Q : Nat := peerHigh53N-1
def peerHigh53U : Nat := 13590*(peerHigh53Q/5000)
private theorem peerHigh53BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh53BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh53BasePrime89 : Nat.Prime 89 := by norm_num
private theorem peerHigh53BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh53BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh53BasePrime355819 : Nat.Prime 355819 := by norm_num
private theorem peerHigh53BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh53BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh53BasePrime137 : Nat.Prime 137 := by norm_num
private theorem peerHigh53BasePrime1483 : Nat.Prime 1483 := by norm_num
private theorem peerHigh53BasePrime26818573 : Nat.Prime 26818573 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(137,1),(1483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh53BasePrime2 | exact peerHigh53BasePrime3 | exact peerHigh53BasePrime11 | exact peerHigh53BasePrime137 | exact peerHigh53BasePrime1483
  · decide +kernel
private theorem peerHigh53BasePrime1072742921 : Nat.Prime 1072742921 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(26818573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh53BasePrime2 | exact peerHigh53BasePrime5 | exact peerHigh53BasePrime26818573
  · decide +kernel
private theorem peerHigh53BasePrime737448869502901669 : Nat.Prime 737448869502901669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(23,1),(355819,1),(1072742921,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh53BasePrime2 | exact peerHigh53BasePrime3 | exact peerHigh53BasePrime7 | exact peerHigh53BasePrime23 | exact peerHigh53BasePrime355819 | exact peerHigh53BasePrime1072742921
  · decide +kernel
private theorem peerHigh53BasePrime393797696314549491247 : Nat.Prime 393797696314549491247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(89,1),(737448869502901669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh53BasePrime2 | exact peerHigh53BasePrime3 | exact peerHigh53BasePrime89 | exact peerHigh53BasePrime737448869502901669
  · decide +kernel
theorem peerHigh53PrimeP : peerHigh53P.Prime := peerHigh53BasePrime393797696314549491247
theorem peerHigh53PrimeQ : peerHigh53Q.Prime :=
  companion_pair_pocklington peerHigh53P 249 peerHigh53Q peerHigh53N 3 17041 peerHigh53PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh53Window : intervalExcluded (peerHigh53Q+1) peerHigh53U :=
  prime_power_adjacent_window_both peerHigh53Q 0 peerHigh53P 248 peerHigh53Q peerHigh53U 2 38
    peerHigh53PrimeQ peerHigh53PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh53Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh53U :=
  intervalExcluded_join _ peerHigh52U _ _ peerHigh52Interval peerHigh53Window (by decide +kernel)
theorem peerHigh53Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh53U :=
  intervalExcluded_join _ peerHigh52U _ _ (peerHigh52Joined h) peerHigh53Window (by decide +kernel)
#print axioms peerHigh53PrimeQ
#print axioms peerHigh53Window
#print axioms peerHigh53Interval
#print axioms peerHigh53Joined
end Erdos287
