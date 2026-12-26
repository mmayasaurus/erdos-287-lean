module
public import W727
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w728P : Nat := 15149357
def w728H : Nat := w728P^471
def w728N : Nat := 6*w728H
def w728Q : Nat := w728N+1
def w728U : Nat := 13590*(w728N/5000)
private theorem w728BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w728BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w728BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w728BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w728BasePrime15149357 : Nat.Prime 15149357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(79,1),(191,1),(251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w728BasePrime2 | exact w728BasePrime79 | exact w728BasePrime191 | exact w728BasePrime251
  · decide +kernel
theorem w728PrimeP : w728P.Prime := w728BasePrime15149357
theorem w728PrimeQ : w728Q.Prime :=
  prime_power_pocklington_fast w728P 471 w728Q 2 w728PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w728Window : intervalExcluded (w728N+1) w728U :=
  prime_power_adjacent_window w728P 470 w728Q w728N w728U 16 2
    w728PrimeP w728PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w728Complete : intervalExcluded 2 w728U :=
  intervalExcluded_join _ _ _ _ w727Complete w728Window (by decide +kernel)
theorem gap_at_least_three_w728 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w728U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w728Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w728PrimeQ
#print axioms w728Window
#print axioms gap_at_least_three_w728
end Erdos287
