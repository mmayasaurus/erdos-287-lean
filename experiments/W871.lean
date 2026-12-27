module
public import W870
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w871P : Nat := 2777767
def w871H : Nat := w871P^529
def w871N : Nat := 4*w871H
def w871Q : Nat := w871N+1
def w871U : Nat := 13590*(w871N/5000)
private theorem w871BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w871BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w871BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w871BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w871BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w871BasePrime2777767 : Nat.Prime 2777767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17,1),(113,1),(241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w871BasePrime2 | exact w871BasePrime3 | exact w871BasePrime17 | exact w871BasePrime113 | exact w871BasePrime241
  · decide +kernel
theorem w871PrimeP : w871P.Prime := w871BasePrime2777767
theorem w871PrimeQ : w871Q.Prime :=
  prime_power_pocklington_fast w871P 529 w871Q 2 w871PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w871Window : intervalExcluded (w871N+1) w871U :=
  prime_power_adjacent_window w871P 528 w871Q w871N w871U 10 2
    w871PrimeP w871PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w871Complete : intervalExcluded 2 w871U :=
  intervalExcluded_join _ _ _ _ w870Complete w871Window (by decide +kernel)
theorem gap_at_least_three_w871 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w871U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w871Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w871PrimeQ
#print axioms w871Window
#print axioms gap_at_least_three_w871
end Erdos287
