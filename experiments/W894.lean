module
public import W893
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w894P : Nat := 1041017248241
def w894H : Nat := w894P^284
def w894N : Nat := 6*w894H
def w894Q : Nat := w894N+1
def w894U : Nat := 13590*(w894N/5000)
private theorem w894BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w894BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w894BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w894BasePrime11987 : Nat.Prime 11987 := by norm_num
private theorem w894BasePrime63857 : Nat.Prime 63857 := by norm_num
private theorem w894BasePrime1041017248241 : Nat.Prime 1041017248241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(5,1),(17,1),(11987,1),(63857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w894BasePrime2 | exact w894BasePrime5 | exact w894BasePrime17 | exact w894BasePrime11987 | exact w894BasePrime63857
  · decide +kernel
theorem w894PrimeP : w894P.Prime := w894BasePrime1041017248241
theorem w894PrimeQ : w894Q.Prime :=
  prime_power_pocklington_fast w894P 284 w894Q 2 w894PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w894Window : intervalExcluded (w894N+1) w894U :=
  prime_power_adjacent_window w894P 283 w894Q w894N w894U 16 2
    w894PrimeP w894PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w894Complete : intervalExcluded 2 w894U :=
  intervalExcluded_join _ _ _ _ w893Complete w894Window (by decide +kernel)
theorem gap_at_least_three_w894 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w894U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w894Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w894PrimeQ
#print axioms w894Window
#print axioms gap_at_least_three_w894
end Erdos287
