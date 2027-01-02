import PeerHighWindow37
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh38P : Nat := 63602061394037359
def peerHigh38H : Nat := peerHigh38P^305
def peerHigh38N : Nat := 12*peerHigh38H
def peerHigh38Q : Nat := peerHigh38N-1
def peerHigh38U : Nat := 13590*(peerHigh38Q/5000)
private theorem peerHigh38BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh38BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh38BasePrime283 : Nat.Prime 283 := by norm_num
private theorem peerHigh38BasePrime5419 : Nat.Prime 5419 := by norm_num
private theorem peerHigh38BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh38BasePrime4549 : Nat.Prime 4549 := by norm_num
private theorem peerHigh38BasePrime29221 : Nat.Prime 29221 := by norm_num
private theorem peerHigh38BasePrime6912169109 : Nat.Prime 6912169109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(4549,1),(29221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh38BasePrime2 | exact peerHigh38BasePrime13 | exact peerHigh38BasePrime4549 | exact peerHigh38BasePrime29221
  · decide +kernel
private theorem peerHigh38BasePrime63602061394037359 : Nat.Prime 63602061394037359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(283,1),(5419,1),(6912169109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh38BasePrime2 | exact peerHigh38BasePrime3 | exact peerHigh38BasePrime283 | exact peerHigh38BasePrime5419 | exact peerHigh38BasePrime6912169109
  · decide +kernel
theorem peerHigh38PrimeP : peerHigh38P.Prime := peerHigh38BasePrime63602061394037359
theorem peerHigh38PrimeQ : peerHigh38Q.Prime :=
  companion_pair_pocklington peerHigh38P 305 peerHigh38Q peerHigh38N 3 17030 peerHigh38PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh38Window : intervalExcluded (peerHigh38Q+1) peerHigh38U :=
  prime_power_adjacent_window_both peerHigh38Q 0 peerHigh38P 304 peerHigh38Q peerHigh38U 2 32
    peerHigh38PrimeQ peerHigh38PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh38Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh38U :=
  intervalExcluded_join _ peerHigh37U _ _ peerHigh37Interval peerHigh38Window (by decide +kernel)
theorem peerHigh38Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh38U :=
  intervalExcluded_join _ peerHigh37U _ _ (peerHigh37Joined h) peerHigh38Window (by decide +kernel)
#print axioms peerHigh38PrimeQ
#print axioms peerHigh38Window
#print axioms peerHigh38Interval
#print axioms peerHigh38Joined
end Erdos287
