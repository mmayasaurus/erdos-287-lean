import PeerHighWindow6
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh7P : Nat := 445967660497152943
def peerHigh7H : Nat := peerHigh7P^290
def peerHigh7N : Nat := 6*peerHigh7H
def peerHigh7Q : Nat := peerHigh7N-1
def peerHigh7U : Nat := 13590*(peerHigh7Q/5000)
private theorem peerHigh7BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh7BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh7BasePrime29 : Nat.Prime 29 := by norm_num
private theorem peerHigh7BasePrime37 : Nat.Prime 37 := by norm_num
private theorem peerHigh7BasePrime127 : Nat.Prime 127 := by norm_num
private theorem peerHigh7BasePrime149 : Nat.Prime 149 := by norm_num
private theorem peerHigh7BasePrime6977 : Nat.Prime 6977 := by norm_num
private theorem peerHigh7BasePrime174893 : Nat.Prime 174893 := by norm_num
private theorem peerHigh7BasePrime445967660497152943 : Nat.Prime 445967660497152943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(29,1),(37,1),(127,1),(149,1),(6977,1),(174893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh7BasePrime2 | exact peerHigh7BasePrime3 | exact peerHigh7BasePrime29 | exact peerHigh7BasePrime37 | exact peerHigh7BasePrime127 | exact peerHigh7BasePrime149 | exact peerHigh7BasePrime6977 | exact peerHigh7BasePrime174893
  · decide +kernel
theorem peerHigh7PrimeP : peerHigh7P.Prime := peerHigh7BasePrime445967660497152943
theorem peerHigh7PrimeQ : peerHigh7Q.Prime :=
  companion_pair_pocklington peerHigh7P 290 peerHigh7Q peerHigh7N 3 17007 peerHigh7PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh7Window : intervalExcluded (peerHigh7Q+1) peerHigh7U :=
  prime_power_adjacent_window_both peerHigh7Q 0 peerHigh7P 289 peerHigh7Q peerHigh7U 2 16
    peerHigh7PrimeQ peerHigh7PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh7Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh7U :=
  intervalExcluded_join _ peerHigh6U _ _ peerHigh6Interval peerHigh7Window (by decide +kernel)
theorem peerHigh7Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh7U :=
  intervalExcluded_join _ peerHigh6U _ _ (peerHigh6Joined h) peerHigh7Window (by decide +kernel)
#print axioms peerHigh7PrimeQ
#print axioms peerHigh7Window
#print axioms peerHigh7Interval
#print axioms peerHigh7Joined
end Erdos287
