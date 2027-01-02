import PeerHighWindow57
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh58P : Nat := 161874685185312120890963
def peerHigh58H : Nat := peerHigh58P^221
def peerHigh58N : Nat := 14*peerHigh58H
def peerHigh58Q : Nat := peerHigh58N+1
def peerHigh58U : Nat := 13590*(peerHigh58N/5000)
private theorem peerHigh58BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh58BasePrime131 : Nat.Prime 131 := by norm_num
private theorem peerHigh58BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh58BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh58BasePrime13 : Nat.Prime 13 := by norm_num
private theorem peerHigh58BasePrime1031 : Nat.Prime 1031 := by norm_num
private theorem peerHigh58BasePrime44123 : Nat.Prime 44123 := by norm_num
private theorem peerHigh58BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh58BasePrime122839 : Nat.Prime 122839 := by norm_num
private theorem peerHigh58BasePrime99499591 : Nat.Prime 99499591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,4),(5,1),(122839,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh58BasePrime2 | exact peerHigh58BasePrime3 | exact peerHigh58BasePrime5 | exact peerHigh58BasePrime122839
  · decide +kernel
private theorem peerHigh58BasePrime6964971371 : Nat.Prime 6964971371 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(99499591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh58BasePrime2 | exact peerHigh58BasePrime5 | exact peerHigh58BasePrime7 | exact peerHigh58BasePrime99499591
  · decide +kernel
private theorem peerHigh58BasePrime617842309867603514851 : Nat.Prime 617842309867603514851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,2),(13,1),(1031,1),(44123,1),(6964971371,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh58BasePrime2 | exact peerHigh58BasePrime3 | exact peerHigh58BasePrime5 | exact peerHigh58BasePrime13 | exact peerHigh58BasePrime1031 | exact peerHigh58BasePrime44123 | exact peerHigh58BasePrime6964971371
  · decide +kernel
private theorem peerHigh58BasePrime161874685185312120890963 : Nat.Prime 161874685185312120890963 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(131,1),(617842309867603514851,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh58BasePrime2 | exact peerHigh58BasePrime131 | exact peerHigh58BasePrime617842309867603514851
  · decide +kernel
theorem peerHigh58PrimeP : peerHigh58P.Prime := peerHigh58BasePrime161874685185312120890963
theorem peerHigh58PrimeQ : peerHigh58Q.Prime :=
  prime_power_pocklington_fast peerHigh58P 221 peerHigh58Q 2 peerHigh58PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh58Window : intervalExcluded (peerHigh58N+1) peerHigh58U :=
  prime_power_adjacent_window peerHigh58P 220 peerHigh58Q peerHigh58N peerHigh58U 38 2
    peerHigh58PrimeP peerHigh58PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh58Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh58U :=
  intervalExcluded_join _ peerHigh57U _ _ peerHigh57Interval peerHigh58Window (by decide +kernel)
theorem peerHigh58Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh58U :=
  intervalExcluded_join _ peerHigh57U _ _ (peerHigh57Joined h) peerHigh58Window (by decide +kernel)
#print axioms peerHigh58PrimeQ
#print axioms peerHigh58Window
#print axioms peerHigh58Interval
#print axioms peerHigh58Joined
end Erdos287
