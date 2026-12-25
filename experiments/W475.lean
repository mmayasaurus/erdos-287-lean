module
public import W474
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w475P : Nat := 3372247
def w475H : Nat := w475P^511
def w475N : Nat := 4*w475H
def w475Q : Nat := w475N+1
def w475U : Nat := 13590*(w475N/5000)
private theorem w475BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w475BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w475BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w475BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w475BasePrime3372247 : Nat.Prime 3372247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,3),(197,1),(317,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w475BasePrime2 | exact w475BasePrime3 | exact w475BasePrime197 | exact w475BasePrime317
  · decide +kernel
theorem w475PrimeP : w475P.Prime := w475BasePrime3372247
theorem w475PrimeQ : w475Q.Prime :=
  prime_power_pocklington_fast w475P 511 w475Q 2 w475PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w475Window : intervalExcluded (w475N+1) w475U :=
  prime_power_adjacent_window w475P 510 w475Q w475N w475U 10 2
    w475PrimeP w475PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w475Complete : intervalExcluded 2 w475U :=
  intervalExcluded_join _ _ _ _ w474Complete w475Window (by decide +kernel)
theorem gap_at_least_three_w475 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w475U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w475Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w475PrimeQ
#print axioms w475Window
#print axioms gap_at_least_three_w475
end Erdos287
