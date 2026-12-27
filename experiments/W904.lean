module
public import W903
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w904P : Nat := 87739787
def w904H : Nat := w904P^430
def w904N : Nat := 4*w904H
def w904Q : Nat := w904N+1
def w904U : Nat := 13590*(w904N/5000)
private theorem w904BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w904BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w904BasePrime409999 : Nat.Prime 409999 := by norm_num
private theorem w904BasePrime87739787 : Nat.Prime 87739787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(107,1),(409999,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w904BasePrime2 | exact w904BasePrime107 | exact w904BasePrime409999
  · decide +kernel
theorem w904PrimeP : w904P.Prime := w904BasePrime87739787
theorem w904PrimeQ : w904Q.Prime :=
  prime_power_pocklington_fast w904P 430 w904Q 2 w904PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w904Window : intervalExcluded (w904N+1) w904U :=
  prime_power_adjacent_window w904P 429 w904Q w904N w904U 10 2
    w904PrimeP w904PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w904Complete : intervalExcluded 2 w904U :=
  intervalExcluded_join _ _ _ _ w903Complete w904Window (by decide +kernel)
theorem gap_at_least_three_w904 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w904U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w904Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w904PrimeQ
#print axioms w904Window
#print axioms gap_at_least_three_w904
end Erdos287
