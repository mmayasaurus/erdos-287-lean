import PeerHighWindow25
import CompanionPair
import ReversePowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def peerHigh26P : Nat := 4414621
def peerHigh26H : Nat := peerHigh26P^771
def peerHigh26N : Nat := 2*peerHigh26H
def peerHigh26Q : Nat := peerHigh26N-1
def peerHigh26U : Nat := 13590*(peerHigh26Q/5000)
private theorem peerHigh26BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh26BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh26BasePrime5 : Nat.Prime 5 := by norm_num
private theorem peerHigh26BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh26BasePrime23 : Nat.Prime 23 := by norm_num
private theorem peerHigh26BasePrime457 : Nat.Prime 457 := by norm_num
private theorem peerHigh26BasePrime4414621 : Nat.Prime 4414621 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(5,1),(7,1),(23,1),(457,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh26BasePrime2 | exact peerHigh26BasePrime3 | exact peerHigh26BasePrime5 | exact peerHigh26BasePrime7 | exact peerHigh26BasePrime23 | exact peerHigh26BasePrime457
  · decide +kernel
theorem peerHigh26PrimeP : peerHigh26P.Prime := peerHigh26BasePrime4414621
theorem peerHigh26PrimeQ : peerHigh26Q.Prime :=
  companion_pair_pocklington peerHigh26P 771 peerHigh26Q peerHigh26N 15 17021 peerHigh26PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peerHigh26Window : intervalExcluded (peerHigh26Q+1) peerHigh26U :=
  prime_power_adjacent_window_both peerHigh26Q 0 peerHigh26P 770 peerHigh26Q peerHigh26U 2 5
    peerHigh26PrimeQ peerHigh26PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)

theorem peerHigh26Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh26U :=
  intervalExcluded_join _ peerHigh25U _ _ peerHigh25Interval peerHigh26Window (by decide +kernel)
theorem peerHigh26Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh26U :=
  intervalExcluded_join _ peerHigh25U _ _ (peerHigh25Joined h) peerHigh26Window (by decide +kernel)
#print axioms peerHigh26PrimeQ
#print axioms peerHigh26Window
#print axioms peerHigh26Interval
#print axioms peerHigh26Joined
end Erdos287
