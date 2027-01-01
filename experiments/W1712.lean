module
public import W1711
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1712P : Nat := 59098552991
def w1712H : Nat := w1712P^331
def w1712N : Nat := 8*w1712H
def w1712Q : Nat := w1712N+1
def w1712U : Nat := 13590*(w1712N/5000)
private theorem w1712BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1712BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1712BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1712BasePrime827 : Nat.Prime 827 := by norm_num
private theorem w1712BasePrime420361 : Nat.Prime 420361 := by norm_num
private theorem w1712BasePrime59098552991 : Nat.Prime 59098552991 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(17,1),(827,1),(420361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1712BasePrime2 | exact w1712BasePrime5 | exact w1712BasePrime17 | exact w1712BasePrime827 | exact w1712BasePrime420361
  · decide +kernel
theorem w1712PrimeP : w1712P.Prime := w1712BasePrime59098552991
theorem w1712PrimeQ : w1712Q.Prime :=
  prime_power_pocklington_fast w1712P 331 w1712Q 2 w1712PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1712Window : intervalExcluded (w1712N+1) w1712U :=
  prime_power_adjacent_window w1712P 330 w1712Q w1712N w1712U 21 2
    w1712PrimeP w1712PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1712Complete : intervalExcluded 2 w1712U :=
  intervalExcluded_join _ _ _ _ w1711Complete w1712Window (by decide +kernel)
theorem gap_at_least_three_w1712 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1712U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1712Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1712PrimeQ
#print axioms w1712Window
#print axioms gap_at_least_three_w1712
end Erdos287
