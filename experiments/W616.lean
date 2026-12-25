module
public import W615
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w616P : Nat := 278671931
def w616H : Nat := w616P^398
def w616N : Nat := 2*w616H
def w616Q : Nat := w616N-1
def w616U : Nat := 13590*(w616Q/5000)
private theorem w616BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w616BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w616BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w616BasePrime592919 : Nat.Prime 592919 := by norm_num
private theorem w616BasePrime278671931 : Nat.Prime 278671931 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(47,1),(592919,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w616BasePrime2 | exact w616BasePrime5 | exact w616BasePrime47 | exact w616BasePrime592919
  · decide +kernel
theorem w616PrimeP : w616P.Prime := w616BasePrime278671931
theorem w616PrimeQ : w616Q.Prime :=
  companion_pair_pocklington w616P 398 w616Q w616N 15 11168 w616PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w616Window : intervalExcluded (w616Q+1) w616U :=
  prime_power_adjacent_window_both w616Q 0 w616P 397 w616Q w616U 2 5
    w616PrimeQ w616PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w616Complete : intervalExcluded 2 w616U :=
  intervalExcluded_join _ _ _ _ w615Complete w616Window (by decide +kernel)
theorem gap_at_least_three_w616 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w616U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w616Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w616PrimeQ
#print axioms w616Window
#print axioms gap_at_least_three_w616
end Erdos287
