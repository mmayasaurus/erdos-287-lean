import PeerHighWindow55
import GeneralPowerWindow
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def peerHigh56P : Nat := 582193223000497850009
def peerHigh56H : Nat := peerHigh56P^247
def peerHigh56N : Nat := 12*peerHigh56H
def peerHigh56Q : Nat := peerHigh56N+1
def peerHigh56U : Nat := 13590*(peerHigh56N/5000)
private theorem peerHigh56BasePrime2 : Nat.Prime 2 := by norm_num
private theorem peerHigh56BasePrime3 : Nat.Prime 3 := by norm_num
private theorem peerHigh56BasePrime587 : Nat.Prime 587 := by norm_num
private theorem peerHigh56BasePrime1014337 : Nat.Prime 1014337 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,3),(587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact peerHigh56BasePrime2 | exact peerHigh56BasePrime3 | exact peerHigh56BasePrime587
  · decide +kernel
private theorem peerHigh56BasePrime512573 : Nat.Prime 512573 := by norm_num
private theorem peerHigh56BasePrime1025147 : Nat.Prime 1025147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(512573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact peerHigh56BasePrime2 | exact peerHigh56BasePrime512573
  · decide +kernel
private theorem peerHigh56BasePrime7 : Nat.Prime 7 := by norm_num
private theorem peerHigh56BasePrime11 : Nat.Prime 11 := by norm_num
private theorem peerHigh56BasePrime37871 : Nat.Prime 37871 := by norm_num
private theorem peerHigh56BasePrime69985609 : Nat.Prime 69985609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,1),(7,1),(11,1),(37871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact peerHigh56BasePrime2 | exact peerHigh56BasePrime3 | exact peerHigh56BasePrime7 | exact peerHigh56BasePrime11 | exact peerHigh56BasePrime37871
  · decide +kernel
private theorem peerHigh56BasePrime582193223000497850009 : Nat.Prime 582193223000497850009 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1014337,1),(1025147,1),(69985609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact peerHigh56BasePrime2 | exact peerHigh56BasePrime1014337 | exact peerHigh56BasePrime1025147 | exact peerHigh56BasePrime69985609
  · decide +kernel
theorem peerHigh56PrimeP : peerHigh56P.Prime := peerHigh56BasePrime582193223000497850009
theorem peerHigh56PrimeQ : peerHigh56Q.Prime :=
  prime_power_pocklington_fast peerHigh56P 247 peerHigh56Q 2 peerHigh56PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem peerHigh56Window : intervalExcluded (peerHigh56N+1) peerHigh56U :=
  prime_power_adjacent_window peerHigh56P 246 peerHigh56Q peerHigh56N peerHigh56U 32 2
    peerHigh56PrimeP peerHigh56PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem peerHigh56Interval : intervalExcluded (1053741*2^16970/1000000) peerHigh56U :=
  intervalExcluded_join _ peerHigh55U _ _ peerHigh55Interval peerHigh56Window (by decide +kernel)
theorem peerHigh56Joined (h : intervalExcluded 2 (1053741*2^16970/1000000)) : intervalExcluded 2 peerHigh56U :=
  intervalExcluded_join _ peerHigh55U _ _ (peerHigh55Joined h) peerHigh56Window (by decide +kernel)
#print axioms peerHigh56PrimeQ
#print axioms peerHigh56Window
#print axioms peerHigh56Interval
#print axioms peerHigh56Joined
end Erdos287
