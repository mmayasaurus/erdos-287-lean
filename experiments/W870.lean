module
public import W869
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w870P : Nat := 9962063
def w870H : Nat := w870P^487
def w870N : Nat := 6*w870H
def w870Q : Nat := w870N+1
def w870U : Nat := 13590*(w870N/5000)
private theorem w870BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w870BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w870BasePrime452821 : Nat.Prime 452821 := by norm_num
private theorem w870BasePrime9962063 : Nat.Prime 9962063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(452821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w870BasePrime2 | exact w870BasePrime11 | exact w870BasePrime452821
  · decide +kernel
theorem w870PrimeP : w870P.Prime := w870BasePrime9962063
theorem w870PrimeQ : w870Q.Prime :=
  prime_power_pocklington_fast w870P 487 w870Q 2 w870PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w870Window : intervalExcluded (w870N+1) w870U :=
  prime_power_adjacent_window w870P 486 w870Q w870N w870U 16 2
    w870PrimeP w870PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w870Complete : intervalExcluded 2 w870U :=
  intervalExcluded_join _ _ _ _ w869Complete w870Window (by decide +kernel)
theorem gap_at_least_three_w870 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w870U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w870Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w870PrimeQ
#print axioms w870Window
#print axioms gap_at_least_three_w870
end Erdos287
