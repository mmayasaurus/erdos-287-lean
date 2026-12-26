module
public import W787
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w788P : Nat := 6795664483
def w788H : Nat := w788P^345
def w788N : Nat := 6*w788H
def w788Q : Nat := w788N+1
def w788U : Nat := 13590*(w788N/5000)
private theorem w788BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w788BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w788BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w788BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w788BasePrime349 : Nat.Prime 349 := by norm_num
private theorem w788BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w788BasePrime6795664483 : Nat.Prime 6795664483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(29,1),(47,1),(349,1),(2381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w788BasePrime2 | exact w788BasePrime3 | exact w788BasePrime29 | exact w788BasePrime47 | exact w788BasePrime349 | exact w788BasePrime2381
  · decide +kernel
theorem w788PrimeP : w788P.Prime := w788BasePrime6795664483
theorem w788PrimeQ : w788Q.Prime :=
  prime_power_pocklington_fast w788P 345 w788Q 2 w788PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w788Window : intervalExcluded (w788N+1) w788U :=
  prime_power_adjacent_window w788P 344 w788Q w788N w788U 16 2
    w788PrimeP w788PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w788Complete : intervalExcluded 2 w788U :=
  intervalExcluded_join _ _ _ _ w787Complete w788Window (by decide +kernel)
theorem gap_at_least_three_w788 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w788U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w788Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w788PrimeQ
#print axioms w788Window
#print axioms gap_at_least_three_w788
end Erdos287
