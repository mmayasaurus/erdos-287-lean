module
public import W1219
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1220P : Nat := 39688082459
def w1220H : Nat := w1220P^328
def w1220N : Nat := 6*w1220H
def w1220Q : Nat := w1220N+1
def w1220U : Nat := 13590*(w1220N/5000)
private theorem w1220BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1220BasePrime431 : Nat.Prime 431 := by norm_num
private theorem w1220BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1220BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1220BasePrime6047 : Nat.Prime 6047 := by norm_num
private theorem w1220BasePrime46041859 : Nat.Prime 46041859 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,4),(47,1),(6047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1220BasePrime2 | exact w1220BasePrime3 | exact w1220BasePrime47 | exact w1220BasePrime6047
  · decide +kernel
private theorem w1220BasePrime39688082459 : Nat.Prime 39688082459 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(431,1),(46041859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1220BasePrime2 | exact w1220BasePrime431 | exact w1220BasePrime46041859
  · decide +kernel
theorem w1220PrimeP : w1220P.Prime := w1220BasePrime39688082459
theorem w1220PrimeQ : w1220Q.Prime :=
  prime_power_pocklington_fast w1220P 328 w1220Q 2 w1220PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1220Window : intervalExcluded (w1220N+1) w1220U :=
  prime_power_adjacent_window w1220P 327 w1220Q w1220N w1220U 16 2
    w1220PrimeP w1220PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1220Complete : intervalExcluded 2 w1220U :=
  intervalExcluded_join _ _ _ _ w1219Complete w1220Window (by decide +kernel)
theorem gap_at_least_three_w1220 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1220U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1220Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1220PrimeQ
#print axioms w1220Window
#print axioms gap_at_least_three_w1220
end Erdos287
