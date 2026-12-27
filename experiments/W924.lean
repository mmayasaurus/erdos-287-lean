module
public import W923
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w924P : Nat := 25757827773493
def w924H : Nat := w924P^255
def w924N : Nat := 10*w924H
def w924Q : Nat := w924N+1
def w924U : Nat := 13590*(w924N/5000)
private theorem w924BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w924BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w924BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w924BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w924BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w924BasePrime3359 : Nat.Prime 3359 := by norm_num
private theorem w924BasePrime2168167321 : Nat.Prime 2168167321 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(5,1),(11,1),(163,1),(3359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w924BasePrime2 | exact w924BasePrime3 | exact w924BasePrime5 | exact w924BasePrime11 | exact w924BasePrime163 | exact w924BasePrime3359
  · decide +kernel
private theorem w924BasePrime2146485647791 : Nat.Prime 2146485647791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(5,1),(11,1),(2168167321,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w924BasePrime2 | exact w924BasePrime3 | exact w924BasePrime5 | exact w924BasePrime11 | exact w924BasePrime2168167321
  · decide +kernel
private theorem w924BasePrime25757827773493 : Nat.Prime 25757827773493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(2146485647791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w924BasePrime2 | exact w924BasePrime3 | exact w924BasePrime2146485647791
  · decide +kernel
theorem w924PrimeP : w924P.Prime := w924BasePrime25757827773493
theorem w924PrimeQ : w924Q.Prime :=
  prime_power_pocklington_fast w924P 255 w924Q 2 w924PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w924Window : intervalExcluded (w924N+1) w924U :=
  prime_power_adjacent_window w924P 254 w924Q w924N w924U 27 2
    w924PrimeP w924PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w924Complete : intervalExcluded 2 w924U :=
  intervalExcluded_join _ _ _ _ w923Complete w924Window (by decide +kernel)
theorem gap_at_least_three_w924 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w924U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w924Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w924PrimeQ
#print axioms w924Window
#print axioms gap_at_least_three_w924
end Erdos287
