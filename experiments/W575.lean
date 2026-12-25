module
public import W574
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w575P : Nat := 13584198851
def w575H : Nat := w575P^331
def w575N : Nat := 6*w575H
def w575Q : Nat := w575N+1
def w575U : Nat := 13590*(w575N/5000)
private theorem w575BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w575BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w575BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w575BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w575BasePrime48541 : Nat.Prime 48541 := by norm_num
private theorem w575BasePrime13584198851 : Nat.Prime 13584198851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(29,1),(193,1),(48541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w575BasePrime2 | exact w575BasePrime5 | exact w575BasePrime29 | exact w575BasePrime193 | exact w575BasePrime48541
  · decide +kernel
theorem w575PrimeP : w575P.Prime := w575BasePrime13584198851
theorem w575PrimeQ : w575Q.Prime :=
  prime_power_pocklington_fast w575P 331 w575Q 2 w575PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w575Window : intervalExcluded (w575N+1) w575U :=
  prime_power_adjacent_window w575P 330 w575Q w575N w575U 16 2
    w575PrimeP w575PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w575Complete : intervalExcluded 2 w575U :=
  intervalExcluded_join _ _ _ _ w574Complete w575Window (by decide +kernel)
theorem gap_at_least_three_w575 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w575U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w575Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w575PrimeQ
#print axioms w575Window
#print axioms gap_at_least_three_w575
end Erdos287
