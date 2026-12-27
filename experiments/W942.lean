module
public import W941
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w942P : Nat := 4790844751237
def w942H : Nat := w942P^270
def w942N : Nat := 4*w942H
def w942Q : Nat := w942N+1
def w942U : Nat := 13590*(w942N/5000)
private theorem w942BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w942BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w942BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w942BasePrime9901 : Nat.Prime 9901 := by norm_num
private theorem w942BasePrime148793 : Nat.Prime 148793 := by norm_num
private theorem w942BasePrime4790844751237 : Nat.Prime 4790844751237 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(271,1),(9901,1),(148793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w942BasePrime2 | exact w942BasePrime3 | exact w942BasePrime271 | exact w942BasePrime9901 | exact w942BasePrime148793
  · decide +kernel
theorem w942PrimeP : w942P.Prime := w942BasePrime4790844751237
theorem w942PrimeQ : w942Q.Prime :=
  prime_power_pocklington_fast w942P 270 w942Q 2 w942PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w942Window : intervalExcluded (w942N+1) w942U :=
  prime_power_adjacent_window w942P 269 w942Q w942N w942U 10 2
    w942PrimeP w942PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w942Complete : intervalExcluded 2 w942U :=
  intervalExcluded_join _ _ _ _ w941Complete w942Window (by decide +kernel)
theorem gap_at_least_three_w942 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w942U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w942Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w942PrimeQ
#print axioms w942Window
#print axioms gap_at_least_three_w942
end Erdos287
