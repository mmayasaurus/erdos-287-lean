module
public import W217
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w218P : Nat := 310744177
def w218H : Nat := w218P^387
def w218N : Nat := 4*w218H
def w218Q : Nat := w218N+1
def w218U : Nat := 13590*(w218N/5000)
private theorem w218BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w218BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w218BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w218BasePrime59393 : Nat.Prime 59393 := by norm_num
private theorem w218BasePrime310744177 : Nat.Prime 310744177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(109,1),(59393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w218BasePrime2 | exact w218BasePrime3 | exact w218BasePrime109 | exact w218BasePrime59393
  · decide +kernel
theorem w218PrimeP : w218P.Prime := w218BasePrime310744177
theorem w218PrimeQ : w218Q.Prime :=
  prime_power_pocklington_fast w218P 387 w218Q 2 w218PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w218Window : intervalExcluded (w218N+1) w218U :=
  prime_power_adjacent_window w218P 386 w218Q w218N w218U 10 2
    w218PrimeP w218PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w218Complete : intervalExcluded 2 w218U :=
  intervalExcluded_join _ _ _ _ w217Complete w218Window (by decide +kernel)
theorem gap_at_least_three_w218 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w218U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w218Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w218PrimeQ
#print axioms w218Window
#print axioms gap_at_least_three_w218
end Erdos287
