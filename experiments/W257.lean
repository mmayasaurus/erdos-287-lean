module
public import W256
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w257P : Nat := 2781271973
def w257H : Nat := w257P^349
def w257N : Nat := 4*w257H
def w257Q : Nat := w257N-1
def w257U : Nat := 13590*(w257Q/5000)
private theorem w257BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w257BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w257BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w257BasePrime116041 : Nat.Prime 116041 := by norm_num
private theorem w257BasePrime3249149 : Nat.Prime 3249149 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,1),(116041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w257BasePrime2 | exact w257BasePrime7 | exact w257BasePrime116041
  · decide +kernel
private theorem w257BasePrime6498299 : Nat.Prime 6498299 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3249149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w257BasePrime2 | exact w257BasePrime3249149
  · decide +kernel
private theorem w257BasePrime2781271973 : Nat.Prime 2781271973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(107,1),(6498299,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w257BasePrime2 | exact w257BasePrime107 | exact w257BasePrime6498299
  · decide +kernel
theorem w257PrimeP : w257P.Prime := w257BasePrime2781271973
theorem w257PrimeQ : w257Q.Prime :=
  companion_pair_pocklington w257P 349 w257Q w257N 4 10953 w257PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w257Window : intervalExcluded (w257Q+1) w257U :=
  prime_power_adjacent_window_both w257Q 0 w257P 348 w257Q w257U 2 10
    w257PrimeQ w257PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w257Complete : intervalExcluded 2 w257U :=
  intervalExcluded_join _ _ _ _ w256Complete w257Window (by decide +kernel)
theorem gap_at_least_three_w257 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w257U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w257Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w257PrimeQ
#print axioms w257Window
#print axioms gap_at_least_three_w257
end Erdos287
