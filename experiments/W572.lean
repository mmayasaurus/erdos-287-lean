module
public import W571
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w572P : Nat := 32607560927
def w572H : Nat := w572P^319
def w572N : Nat := 6*w572H
def w572Q : Nat := w572N+1
def w572U : Nat := 13590*(w572N/5000)
private theorem w572BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w572BasePrime233689 : Nat.Prime 233689 := by norm_num
private theorem w572BasePrime69767 : Nat.Prime 69767 := by norm_num
private theorem w572BasePrime32607560927 : Nat.Prime 32607560927 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(233689,1),(69767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w572BasePrime2 | exact w572BasePrime233689 | exact w572BasePrime69767
  · decide +kernel
theorem w572PrimeP : w572P.Prime := w572BasePrime32607560927
theorem w572PrimeQ : w572Q.Prime :=
  prime_power_pocklington_fast w572P 319 w572Q 2 w572PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w572Window : intervalExcluded (w572N+1) w572U :=
  prime_power_adjacent_window w572P 318 w572Q w572N w572U 16 2
    w572PrimeP w572PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w572Complete : intervalExcluded 2 w572U :=
  intervalExcluded_join _ _ _ _ w571Complete w572Window (by decide +kernel)
theorem gap_at_least_three_w572 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w572U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w572Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w572PrimeQ
#print axioms w572Window
#print axioms gap_at_least_three_w572
end Erdos287
