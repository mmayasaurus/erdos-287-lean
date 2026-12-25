module
public import W640
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w641P : Nat := 1058949313
def w641H : Nat := w641P^373
def w641N : Nat := 4*w641H
def w641Q : Nat := w641N+1
def w641U : Nat := 13590*(w641N/5000)
private theorem w641BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w641BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w641BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w641BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w641BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w641BasePrime1058949313 : Nat.Prime 1058949313 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,1),(17,1),(41,2),(193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w641BasePrime2 | exact w641BasePrime3 | exact w641BasePrime17 | exact w641BasePrime41 | exact w641BasePrime193
  · decide +kernel
theorem w641PrimeP : w641P.Prime := w641BasePrime1058949313
theorem w641PrimeQ : w641Q.Prime :=
  prime_power_pocklington_fast w641P 373 w641Q 2 w641PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w641Window : intervalExcluded (w641N+1) w641U :=
  prime_power_adjacent_window w641P 372 w641Q w641N w641U 10 2
    w641PrimeP w641PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w641Complete : intervalExcluded 2 w641U :=
  intervalExcluded_join _ _ _ _ w640Complete w641Window (by decide +kernel)
theorem gap_at_least_three_w641 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w641U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w641Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w641PrimeQ
#print axioms w641Window
#print axioms gap_at_least_three_w641
end Erdos287
