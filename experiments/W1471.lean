module
public import W1470
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1471P : Nat := 344211843587
def w1471H : Nat := w1471P^305
def w1471N : Nat := 6*w1471H
def w1471Q : Nat := w1471N+1
def w1471U : Nat := 13590*(w1471N/5000)
private theorem w1471BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1471BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1471BasePrime64189 : Nat.Prime 64189 := by norm_num
private theorem w1471BasePrime206249 : Nat.Prime 206249 := by norm_num
private theorem w1471BasePrime344211843587 : Nat.Prime 344211843587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(64189,1),(206249,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1471BasePrime2 | exact w1471BasePrime13 | exact w1471BasePrime64189 | exact w1471BasePrime206249
  · decide +kernel
theorem w1471PrimeP : w1471P.Prime := w1471BasePrime344211843587
theorem w1471PrimeQ : w1471Q.Prime :=
  prime_power_pocklington_fast w1471P 305 w1471Q 2 w1471PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1471Window : intervalExcluded (w1471N+1) w1471U :=
  prime_power_adjacent_window w1471P 304 w1471Q w1471N w1471U 16 2
    w1471PrimeP w1471PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1471Complete : intervalExcluded 2 w1471U :=
  intervalExcluded_join _ _ _ _ w1470Complete w1471Window (by decide +kernel)
theorem gap_at_least_three_w1471 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1471U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1471Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1471PrimeQ
#print axioms w1471Window
#print axioms gap_at_least_three_w1471
end Erdos287
