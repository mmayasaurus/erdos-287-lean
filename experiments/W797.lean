module
public import W796
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w797P : Nat := 4654421749349
def w797H : Nat := w797P^268
def w797N : Nat := 2*w797H
def w797Q : Nat := w797N-1
def w797U : Nat := 13590*(w797Q/5000)
private theorem w797BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w797BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w797BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w797BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w797BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w797BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w797BasePrime15131 : Nat.Prime 15131 := by norm_num
private theorem w797BasePrime268544989 : Nat.Prime 268544989 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(17,1),(29,1),(15131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w797BasePrime2 | exact w797BasePrime3 | exact w797BasePrime17 | exact w797BasePrime29 | exact w797BasePrime15131
  · decide +kernel
private theorem w797BasePrime4654421749349 : Nat.Prime 4654421749349 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(619,1),(268544989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w797BasePrime2 | exact w797BasePrime7 | exact w797BasePrime619 | exact w797BasePrime268544989
  · decide +kernel
theorem w797PrimeP : w797P.Prime := w797BasePrime4654421749349
theorem w797PrimeQ : w797Q.Prime :=
  companion_pair_pocklington w797P 268 w797Q w797N 21 11280 w797PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w797Window : intervalExcluded (w797Q+1) w797U :=
  prime_power_adjacent_window_both w797Q 0 w797P 267 w797Q w797U 2 5
    w797PrimeQ w797PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w797Complete : intervalExcluded 2 w797U :=
  intervalExcluded_join _ _ _ _ w796Complete w797Window (by decide +kernel)
theorem gap_at_least_three_w797 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w797U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w797Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w797PrimeQ
#print axioms w797Window
#print axioms gap_at_least_three_w797
end Erdos287
