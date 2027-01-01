module
public import W1586
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1587P : Nat := 1475814706231
def w1587H : Nat := w1587P^291
def w1587N : Nat := 6*w1587H
def w1587Q : Nat := w1587N+1
def w1587U : Nat := 13590*(w1587N/5000)
private theorem w1587BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1587BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1587BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1587BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1587BasePrime967 : Nat.Prime 967 := by norm_num
private theorem w1587BasePrime8741 : Nat.Prime 8741 := by norm_num
private theorem w1587BasePrime49193823541 : Nat.Prime 49193823541 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(97,1),(967,1),(8741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1587BasePrime2 | exact w1587BasePrime3 | exact w1587BasePrime5 | exact w1587BasePrime97 | exact w1587BasePrime967 | exact w1587BasePrime8741
  · decide +kernel
private theorem w1587BasePrime1475814706231 : Nat.Prime 1475814706231 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,1),(5,1),(49193823541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1587BasePrime2 | exact w1587BasePrime3 | exact w1587BasePrime5 | exact w1587BasePrime49193823541
  · decide +kernel
theorem w1587PrimeP : w1587P.Prime := w1587BasePrime1475814706231
theorem w1587PrimeQ : w1587Q.Prime :=
  prime_power_pocklington_fast w1587P 291 w1587Q 2 w1587PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1587Window : intervalExcluded (w1587N+1) w1587U :=
  prime_power_adjacent_window w1587P 290 w1587Q w1587N w1587U 16 2
    w1587PrimeP w1587PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1587Complete : intervalExcluded 2 w1587U :=
  intervalExcluded_join _ _ _ _ w1586Complete w1587Window (by decide +kernel)
theorem gap_at_least_three_w1587 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1587U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1587Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1587PrimeQ
#print axioms w1587Window
#print axioms gap_at_least_three_w1587
end Erdos287
