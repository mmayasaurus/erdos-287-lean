module
public import W506
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w507P : Nat := 47768509
def w507H : Nat := w507P^435
def w507N : Nat := 4*w507H
def w507Q : Nat := w507N+1
def w507U : Nat := 13590*(w507N/5000)
private theorem w507BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w507BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w507BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w507BasePrime23279 : Nat.Prime 23279 := by norm_num
private theorem w507BasePrime47768509 : Nat.Prime 47768509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,3),(19,1),(23279,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w507BasePrime2 | exact w507BasePrime3 | exact w507BasePrime19 | exact w507BasePrime23279
  · decide +kernel
theorem w507PrimeP : w507P.Prime := w507BasePrime47768509
theorem w507PrimeQ : w507Q.Prime :=
  prime_power_pocklington_fast w507P 435 w507Q 2 w507PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w507Window : intervalExcluded (w507N+1) w507U :=
  prime_power_adjacent_window w507P 434 w507Q w507N w507U 10 2
    w507PrimeP w507PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w507Complete : intervalExcluded 2 w507U :=
  intervalExcluded_join _ _ _ _ w506Complete w507Window (by decide +kernel)
theorem gap_at_least_three_w507 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w507U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w507Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w507PrimeQ
#print axioms w507Window
#print axioms gap_at_least_three_w507
end Erdos287
