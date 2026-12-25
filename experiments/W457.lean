module
public import W456
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w457P : Nat := 4196108000983
def w457H : Nat := w457P^264
def w457N : Nat := 10*w457H
def w457Q : Nat := w457N+1
def w457U : Nat := 13590*(w457N/5000)
private theorem w457BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w457BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w457BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w457BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w457BasePrime683 : Nat.Prime 683 := by norm_num
private theorem w457BasePrime21313 : Nat.Prime 21313 := by norm_num
private theorem w457BasePrime4196108000983 : Nat.Prime 4196108000983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(107,1),(449,1),(683,1),(21313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w457BasePrime2 | exact w457BasePrime3 | exact w457BasePrime107 | exact w457BasePrime449 | exact w457BasePrime683 | exact w457BasePrime21313
  · decide +kernel
theorem w457PrimeP : w457P.Prime := w457BasePrime4196108000983
theorem w457PrimeQ : w457Q.Prime :=
  prime_power_pocklington_fast w457P 264 w457Q 2 w457PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w457Window : intervalExcluded (w457N+1) w457U :=
  prime_power_adjacent_window w457P 263 w457Q w457N w457U 27 2
    w457PrimeP w457PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w457Complete : intervalExcluded 2 w457U :=
  intervalExcluded_join _ _ _ _ w456Complete w457Window (by decide +kernel)
theorem gap_at_least_three_w457 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w457U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w457Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w457PrimeQ
#print axioms w457Window
#print axioms gap_at_least_three_w457
end Erdos287
