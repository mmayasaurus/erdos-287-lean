module
public import W1622
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1623P : Nat := 82795217143
def w1623H : Nat := w1623P^325
def w1623N : Nat := 4*w1623H
def w1623Q : Nat := w1623N+1
def w1623U : Nat := 13590*(w1623N/5000)
private theorem w1623BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1623BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1623BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1623BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1623BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1623BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1623BasePrime14347 : Nat.Prime 14347 := by norm_num
private theorem w1623BasePrime1254472987 : Nat.Prime 1254472987 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(19,1),(59,1),(14347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1623BasePrime2 | exact w1623BasePrime3 | exact w1623BasePrime13 | exact w1623BasePrime19 | exact w1623BasePrime59 | exact w1623BasePrime14347
  · decide +kernel
private theorem w1623BasePrime82795217143 : Nat.Prime 82795217143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(11,1),(1254472987,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1623BasePrime2 | exact w1623BasePrime3 | exact w1623BasePrime11 | exact w1623BasePrime1254472987
  · decide +kernel
theorem w1623PrimeP : w1623P.Prime := w1623BasePrime82795217143
theorem w1623PrimeQ : w1623Q.Prime :=
  prime_power_pocklington_fast w1623P 325 w1623Q 2 w1623PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1623Window : intervalExcluded (w1623N+1) w1623U :=
  prime_power_adjacent_window w1623P 324 w1623Q w1623N w1623U 10 2
    w1623PrimeP w1623PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1623Complete : intervalExcluded 2 w1623U :=
  intervalExcluded_join _ _ _ _ w1622Complete w1623Window (by decide +kernel)
theorem gap_at_least_three_w1623 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1623U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1623Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1623PrimeQ
#print axioms w1623Window
#print axioms gap_at_least_three_w1623
end Erdos287
