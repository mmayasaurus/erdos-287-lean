module
public import W835
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w836P : Nat := 18965015137
def w836H : Nat := w836P^331
def w836N : Nat := 6*w836H
def w836Q : Nat := w836N+1
def w836U : Nat := 13590*(w836N/5000)
private theorem w836BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w836BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w836BasePrime853 : Nat.Prime 853 := by norm_num
private theorem w836BasePrime25733 : Nat.Prime 25733 := by norm_num
private theorem w836BasePrime18965015137 : Nat.Prime 18965015137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,3),(853,1),(25733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w836BasePrime2 | exact w836BasePrime3 | exact w836BasePrime853 | exact w836BasePrime25733
  · decide +kernel
theorem w836PrimeP : w836P.Prime := w836BasePrime18965015137
theorem w836PrimeQ : w836Q.Prime :=
  prime_power_pocklington_fast w836P 331 w836Q 2 w836PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w836Window : intervalExcluded (w836N+1) w836U :=
  prime_power_adjacent_window w836P 330 w836Q w836N w836U 16 2
    w836PrimeP w836PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w836Complete : intervalExcluded 2 w836U :=
  intervalExcluded_join _ _ _ _ w835Complete w836Window (by decide +kernel)
theorem gap_at_least_three_w836 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w836U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w836Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w836PrimeQ
#print axioms w836Window
#print axioms gap_at_least_three_w836
end Erdos287
