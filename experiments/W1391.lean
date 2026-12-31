module
public import W1390
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1391P : Nat := 30754879484873
def w1391H : Nat := w1391P^260
def w1391N : Nat := 8*w1391H
def w1391Q : Nat := w1391N-1
def w1391U : Nat := 13590*(w1391Q/5000)
private theorem w1391BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1391BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1391BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1391BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1391BasePrime4013 : Nat.Prime 4013 := by norm_num
private theorem w1391BasePrime28309 : Nat.Prime 28309 := by norm_num
private theorem w1391BasePrime13632482041 : Nat.Prime 13632482041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(5,1),(4013,1),(28309,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1391BasePrime2 | exact w1391BasePrime3 | exact w1391BasePrime5 | exact w1391BasePrime4013 | exact w1391BasePrime28309
  · decide +kernel
private theorem w1391BasePrime81794892247 : Nat.Prime 81794892247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13632482041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1391BasePrime2 | exact w1391BasePrime3 | exact w1391BasePrime13632482041
  · decide +kernel
private theorem w1391BasePrime30754879484873 : Nat.Prime 30754879484873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(47,1),(81794892247,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1391BasePrime2 | exact w1391BasePrime47 | exact w1391BasePrime81794892247
  · decide +kernel
theorem w1391PrimeP : w1391P.Prime := w1391BasePrime30754879484873
theorem w1391PrimeQ : w1391Q.Prime :=
  companion_pair_pocklington w1391P 260 w1391Q w1391N 3 11654 w1391PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1391Window : intervalExcluded (w1391Q+1) w1391U :=
  prime_power_adjacent_window_both w1391Q 0 w1391P 259 w1391Q w1391U 2 21
    w1391PrimeQ w1391PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1391Complete : intervalExcluded 2 w1391U :=
  intervalExcluded_join _ _ _ _ w1390Complete w1391Window (by decide +kernel)
theorem gap_at_least_three_w1391 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1391U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1391Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1391PrimeQ
#print axioms w1391Window
#print axioms gap_at_least_three_w1391
end Erdos287
