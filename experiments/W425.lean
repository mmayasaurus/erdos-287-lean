module
public import W424
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w425P : Nat := 21617654791
def w425H : Nat := w425P^322
def w425N : Nat := 6*w425H
def w425Q : Nat := w425N+1
def w425U : Nat := 13590*(w425N/5000)
private theorem w425BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w425BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w425BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w425BasePrime20857 : Nat.Prime 20857 := by norm_num
private theorem w425BasePrime34549 : Nat.Prime 34549 := by norm_num
private theorem w425BasePrime21617654791 : Nat.Prime 21617654791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(20857,1),(34549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w425BasePrime2 | exact w425BasePrime3 | exact w425BasePrime5 | exact w425BasePrime20857 | exact w425BasePrime34549
  · decide +kernel
theorem w425PrimeP : w425P.Prime := w425BasePrime21617654791
theorem w425PrimeQ : w425Q.Prime :=
  prime_power_pocklington_fast w425P 322 w425Q 2 w425PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w425Window : intervalExcluded (w425N+1) w425U :=
  prime_power_adjacent_window w425P 321 w425Q w425N w425U 16 2
    w425PrimeP w425PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w425Complete : intervalExcluded 2 w425U :=
  intervalExcluded_join _ _ _ _ w424Complete w425Window (by decide +kernel)
theorem gap_at_least_three_w425 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w425U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w425Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w425PrimeQ
#print axioms w425Window
#print axioms gap_at_least_three_w425
end Erdos287
