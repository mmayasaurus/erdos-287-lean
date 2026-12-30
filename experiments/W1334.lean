module
public import W1333
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1334P : Nat := 1661905839029
def w1334H : Nat := w1334P^286
def w1334N : Nat := 6*w1334H
def w1334Q : Nat := w1334N+1
def w1334U : Nat := 13590*(w1334N/5000)
private theorem w1334BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1334BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1334BasePrime1427 : Nat.Prime 1427 := by norm_num
private theorem w1334BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1334BasePrime97441 : Nat.Prime 97441 := by norm_num
private theorem w1334BasePrime3507877 : Nat.Prime 3507877 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(97441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1334BasePrime2 | exact w1334BasePrime3 | exact w1334BasePrime97441
  · decide +kernel
private theorem w1334BasePrime1661905839029 : Nat.Prime 1661905839029 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(83,1),(1427,1),(3507877,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1334BasePrime2 | exact w1334BasePrime83 | exact w1334BasePrime1427 | exact w1334BasePrime3507877
  · decide +kernel
theorem w1334PrimeP : w1334P.Prime := w1334BasePrime1661905839029
theorem w1334PrimeQ : w1334Q.Prime :=
  prime_power_pocklington_fast w1334P 286 w1334Q 2 w1334PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1334Window : intervalExcluded (w1334N+1) w1334U :=
  prime_power_adjacent_window w1334P 285 w1334Q w1334N w1334U 16 2
    w1334PrimeP w1334PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1334Complete : intervalExcluded 2 w1334U :=
  intervalExcluded_join _ _ _ _ w1333Complete w1334Window (by decide +kernel)
theorem gap_at_least_three_w1334 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1334U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1334Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1334PrimeQ
#print axioms w1334Window
#print axioms gap_at_least_three_w1334
end Erdos287
