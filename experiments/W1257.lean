module
public import W1256
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1257P : Nat := 74402319908093
def w1257H : Nat := w1257P^251
def w1257N : Nat := 8*w1257H
def w1257Q : Nat := w1257N+1
def w1257U : Nat := 13590*(w1257N/5000)
private theorem w1257BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1257BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1257BasePrime8423 : Nat.Prime 8423 := by norm_num
private theorem w1257BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1257BasePrime228131 : Nat.Prime 228131 := by norm_num
private theorem w1257BasePrime18250481 : Nat.Prime 18250481 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(228131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1257BasePrime2 | exact w1257BasePrime5 | exact w1257BasePrime228131
  · decide +kernel
private theorem w1257BasePrime74402319908093 : Nat.Prime 74402319908093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,2),(8423,1),(18250481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1257BasePrime2 | exact w1257BasePrime11 | exact w1257BasePrime8423 | exact w1257BasePrime18250481
  · decide +kernel
theorem w1257PrimeP : w1257P.Prime := w1257BasePrime74402319908093
theorem w1257PrimeQ : w1257Q.Prime :=
  prime_power_pocklington_fast w1257P 251 w1257Q 2 w1257PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1257Window : intervalExcluded (w1257N+1) w1257U :=
  prime_power_adjacent_window w1257P 250 w1257Q w1257N w1257U 21 2
    w1257PrimeP w1257PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1257Complete : intervalExcluded 2 w1257U :=
  intervalExcluded_join _ _ _ _ w1256Complete w1257Window (by decide +kernel)
theorem gap_at_least_three_w1257 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1257U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1257Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1257PrimeQ
#print axioms w1257Window
#print axioms gap_at_least_three_w1257
end Erdos287
