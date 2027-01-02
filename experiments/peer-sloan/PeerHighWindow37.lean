import PeerHighWindow36
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh37P : Nat := 47466745846596187078327
def peerHigh37H : Nat := peerHigh37P^226
def peerHigh37N : Nat := 12*peerHigh37H
def peerHigh37Q : Nat := peerHigh37N-1
def peerHigh37U : Nat := 13590*(peerHigh37Q/5000)
private theorem peerHigh37BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh37BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh37BasePrime2591 : Nat.Prime 2591 := by norm_num
private theorem peerHigh37BasePrime219977 : Nat.Prime 219977 := by norm_num
private theorem peerHigh37BasePrime37 : Nat.Prime 37 := by norm_num
private theorem peerHigh37BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh37BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh37BasePrime443 : Nat.Prime 443 := by norm_num
private theorem peerHigh37BasePrime9001 : Nat.Prime 9001 := by norm_num
private theorem peerHigh37BasePrime62523106241 : Nat.Prime 62523106241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,6),(5,1),(7,2),(443,1),(9001,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh37BasePrime2 | exact peerHigh37BasePrime5 | exact peerHigh37BasePrime7 | exact peerHigh37BasePrime443 | exact peerHigh37BasePrime9001
  · decide +kernel
private theorem peerHigh37BasePrime13880129585503 : Nat.Prime 13880129585503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(37,1),(62523106241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh37BasePrime2 | exact peerHigh37BasePrime3 | exact peerHigh37BasePrime37 | exact peerHigh37BasePrime62523106241
  · decide +kernel
private theorem peerHigh37BasePrime47466745846596187078327 : Nat.Prime 47466745846596187078327 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(2591,1),(219977,1),(13880129585503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh37BasePrime2 | exact peerHigh37BasePrime3 | exact peerHigh37BasePrime2591 | exact peerHigh37BasePrime219977 | exact peerHigh37BasePrime13880129585503
  · decide +kernel
theorem peerHigh37PrimeP : peerHigh37P.Prime := peerHigh37BasePrime47466745846596187078327
theorem peerHigh37PrimeQ : peerHigh37Q.Prime :=
  companion_pair_pocklington peerHigh37P 226 peerHigh37Q peerHigh37N 3 17030 peerHigh37PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh37Window : intervalExcluded (peerHigh37Q+1) peerHigh37U :=
  prime_power_adjacent_window_both peerHigh37Q 0 peerHigh37P 225 peerHigh37Q peerHigh37U 2 32
    peerHigh37PrimeQ peerHigh37PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh37Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh37U :=
  intervalExcluded_join _ peerHigh36U _ _ peerHigh36Interval peerHigh37Window (by decide +kernel)
theorem peerHigh37Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh37U :=
  intervalExcluded_join _ peerHigh36U _ _ (peerHigh36Joined h) peerHigh37Window (by decide +kernel)
#print axioms peerHigh37PrimeQ
#print axioms peerHigh37Window
#print axioms peerHigh37Interval
#print axioms peerHigh37Joined
end Erdos287
